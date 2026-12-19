/- The prepared policy is shared across transitions. The asset envelope index
   here is built from the actual Certified p at each call; persistent caching
   of that index is measured only in the fixed-asset benchmark. -/
import PreparedIndex
import IndexedTrace
namespace PreparedTrace
open Lean AssuranceEconomics AssetLifecycle IndependentAssetReview LifecycleRuntime IndexedLifecycle PreparedIndex IndexedTrace

structure PolicyIndex (p : Policy) where
  wi : WorldIndex p
  mi : MenuIndex
  menuExact : mi = prepareMenu p

@[noinline] def preparePolicy (p : Policy) : PolicyIndex p := ⟨prepareWorlds p,prepareMenu p,rfl⟩

def currentPrepared {p : Policy} (ix : PolicyIndex p) (s : State p) : Bool :=
  match s.asset with
  | none => false
  | some c =>
    let xs := worldQuery ix.wi s.tick s.revoked
    role p s.reviewer && grant p s.tick "review" s.reviewer c.raw &&
    appQuery (prepareApp c.a) xs && menuQuery ix.mi xs

theorem currentPrepared_eq {p : Policy} (ix : PolicyIndex p) (s : State p) :
    currentPrepared ix s = s.current := by
  cases h : s.asset with
  | none => simp [currentPrepared,State.current,h]
  | some c =>
    simp only [currentPrepared,State.current,h]
    rw [worldQuery_eq,ix.menuExact]
    apply prepared_reusable_eq
    intro w hw
    exact ((world_exact p s.tick s.revoked w).mp hw).1

def passPrepared {p : Policy} (ix : PolicyIndex p) (s : State p) : Bool :=
  match s.asset with
  | none => false
  | some c => currentPrepared ix s && !(live p s.tick s.revoked).isEmpty && isPass c.a.toAsset.verdict

theorem passPrepared_eq {p : Policy} (ix : PolicyIndex p) (s : State p) :
    passPrepared ix s = s.pass := by
  cases h : s.asset with
  | none => simp [passPrepared,State.pass,h]
  | some c => simp [passPrepared,currentPrepared_eq,State.current,State.pass,eligible,h]

def stepPrepared {p : Policy} (ix : PolicyIndex p) (s : State p) (a : Action) : Result p :=
  stepWith (currentPrepared ix) (passPrepared ix) s a

theorem stepPrepared_eq {p : Policy} (ix : PolicyIndex p) (s : State p) (a : Action) :
    stepPrepared ix s a = step s a := by
  have hc : currentPrepared ix = State.current := funext (currentPrepared_eq ix)
  have hp : passPrepared ix = State.pass := funext (passPrepared_eq ix)
  unfold stepPrepared
  rw [hc,hp,original_step_eq]

def runPrepared {p : Policy} (ix : PolicyIndex p) (s : State p) : List Action → State p
  | [] => s
  | a :: rest => runPrepared ix (stepPrepared ix s a).state rest

theorem runPrepared_eq {p : Policy} (ix : PolicyIndex p) (s : State p) (actions : List Action) :
    runPrepared ix s actions = run s actions := by
  induction actions generalizing s with
  | nil => rfl
  | cons a as ih => simp [runPrepared,run,stepPrepared_eq,ih]

#print axioms currentPrepared_eq
#print axioms passPrepared_eq
#print axioms stepPrepared_eq
#print axioms runPrepared_eq
end PreparedTrace
