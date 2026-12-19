/- Exact substitution of the indexed checks into every lifecycle transition.
This reference adapter recompiles indices per call. The timed benchmark, in
contrast, prepares them once for a fixed policy. No claim of faster full traces. -/
import IndexedLifecycle
namespace IndexedTrace
open Lean AssuranceEconomics AssetLifecycle IndependentAssetReview LifecycleRuntime IndexedLifecycle

def passIndexed {p : Policy} (s : State p) : Bool :=
  match s.asset with
  | none => false
  | some c => currentIndexed s && !(live p s.tick s.revoked).isEmpty && isPass c.a.toAsset.verdict

theorem passIndexed_eq {p : Policy} (s : State p) : passIndexed s = s.pass := by
  cases h : s.asset with
  | none => simp [passIndexed,State.pass,h]
  | some c => simp [passIndexed,currentIndexed_eq,State.current,State.pass,eligible,h]

def reviewedWith {p : Policy} (pass : State p → Bool) (s : State p) : State p :=
  { s with epoch := s.epoch+1, executed := none, effected := none,
           duties := if pass s then s.duties else s.duties.enroll p.initialOwner (s.epoch+1) }

def permitWith {p : Policy} (pass : State p → Bool) (s : State p) (i : Nat) (r : Permit) : Bool :=
  decide (r ∈ p.receipts ∧ r.source = i ∧ r.epoch = s.epoch ∧ r.assetRaw = s.assetRaw ∧
    r.fromTick ≤ s.tick ∧ s.tick < r.untilTick) &&
  pass s && grant p s.tick "close" r.owner r.token

def closeWith {p : Policy} (pass : State p → Bool) (s : State p) (actor : String) (r : Permit) : Bool :=
  decide (actor = r.owner) && receiptCheck s.duties.ledger (permitWith pass s) r.receipt

def finalWith {p : Policy} (pass : State p → Bool) (s : State p) (actor : String) : Bool :=
  pass s && grant p s.tick "finalize" actor s.assetRaw &&
    decide (s.executed = some s.epoch) && decide (s.effected = some s.epoch) && s.duties.clear

def assessWith {p : Policy} (current pass : State p → Bool) (s : State p) (raw actor : String) : Result p :=
  let hit := cacheLookup raw s.cache
  let found := match hit with | some c => some c | none => certify p raw
  let next := reviewedWith pass (proposedReview s raw actor)
  ⟨next,current next,if current next then "qualified" else "review_failed",hit.isSome,hit.isNone && found.isSome⟩

def stepWith {p : Policy} (current pass : State p → Bool) (s : State p) : Action → Result p
  | .review raw actor => assessWith current pass s raw actor
  | .advance tick =>
    if s.tick < tick then ⟨reviewedWith pass {s with tick := tick},true,"time_advanced",false,false⟩
    else reject s "clock_not_increasing"
  | .revoke id actor =>
    if (p.supports.any fun e => e.id == id) && !s.revoked.contains id &&
        grant p s.tick "revoke" actor id then
      ⟨reviewedWith pass {s with revoked := id :: s.revoked},true,"revoked",false,false⟩
    else reject s "revocation_denied"
  | .assign i actor recipient =>
    if s.duties.ledger.pending i && decide (s.duties.ledger.owner i = actor) &&
      p.owners.contains recipient && grant p s.tick "assign" actor (toString i ++ ":" ++ recipient) then
      ⟨{s with duties := s.duties.assign i recipient},true,"assigned",false,false⟩
    else reject s "assignment_denied"
  | .discharge actor r =>
    if closeWith pass s actor r then
      ⟨{s with duties := s.duties.discharge (permitWith pass s) r.receipt},true,"discharged",false,false⟩
    else reject s "closure_denied"
  | .execute actor =>
    if pass s && s.duties.clear && grant p s.tick "execute" actor s.assetRaw &&
        s.executed.isNone then
      ⟨{s with executed := some s.epoch},true,"executed",false,false⟩
    else reject s "execution_denied"
  | .effect actor =>
    if pass s && s.duties.clear && grant p s.tick "effect" actor s.assetRaw &&
      decide (s.executed = some s.epoch) && s.effected.isNone then
      ⟨{s with effected := some s.epoch},true,"effect_confirmed",false,false⟩
    else reject s "effect_denied"
  | .finalize actor =>
    if finalWith pass s actor then ⟨s,true,"finalized",false,false⟩
    else reject s "finalization_denied"

theorem original_step_eq {p : Policy} (s : State p) (a : Action) :
    stepWith State.current State.pass s a = step s a := by
  cases a <;> rfl

def stepIndexed {p : Policy} (s : State p) (a : Action) : Result p :=
  stepWith currentIndexed passIndexed s a

theorem stepIndexed_eq {p : Policy} (s : State p) (a : Action) :
    stepIndexed s a = step s a := by
  have hc : (@currentIndexed p) = State.current := funext currentIndexed_eq
  have hp : (@passIndexed p) = State.pass := funext passIndexed_eq
  unfold stepIndexed
  rw [hc,hp,original_step_eq]

def runIndexed {p : Policy} (s : State p) : List Action → State p
  | [] => s
  | a :: as => runIndexed (stepIndexed s a).state as

theorem runIndexed_eq {p : Policy} (s : State p) (actions : List Action) :
    runIndexed s actions = run s actions := by
  induction actions generalizing s with
  | nil => rfl
  | cons a as ih => simp [runIndexed,run,stepIndexed_eq,ih]

#print axioms passIndexed_eq
#print axioms original_step_eq
#print axioms stepIndexed_eq
#print axioms runIndexed_eq

-- All emitted data fields are the upstream data, with the new transition
-- substituted. This reuses the original trace runner via an identical copy
-- generated by reproduce_v2.py; no upstream file is modified.
end IndexedTrace
