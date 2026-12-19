/-
Copyright © 2026 AI Assurance, Inc. All rights reserved.
Target: eab66f51fe462a479aa015c8456c74b158e98d3b, Lean 4.19.0.
Verified with Lean 4.19.0; see observed proof audit.
Does not modify the upstream verifier, policy, gates, or lifecycle transitions.
-/
import AssetLifecycleVerifier

namespace AssetPerformance
open AssuranceEconomics
open AssetLifecycle
open IndependentAssetReview
open LifecycleRuntime

/-- Cache only a successful whole-base menu check. A failed check is NOT a
    certificate that all restricted contexts fail. -/
def fastMenu (p : Policy) (xs : List World) (baseOK : Bool) : Bool :=
  if baseOK then true else menuOK p xs

theorem fastMenu_eq (p : Policy) (xs : List World) (baseOK : Bool)
    (bound : baseOK = true → menuOK p p.base = true)
    (sub : ∀ w ∈ xs, w ∈ p.base) :
    fastMenu p xs baseOK = menuOK p xs := by
  by_cases h : baseOK = true
  · have ok := base_menu_stable p xs sub (bound h)
    simp [fastMenu, h, ok]
  · simp [fastMenu, h]

/-- world_exact supplies the subset premise for every tick and revoked set. -/
theorem fastMenu_worlds_eq (p : Policy) (t : Nat) (revoked : List String)
    (baseOK : Bool) (bound : baseOK = true → menuOK p p.base = true) :
    fastMenu p (worlds p t revoked) baseOK = menuOK p (worlds p t revoked) := by
  apply fastMenu_eq p _ baseOK bound
  intro w hw
  exact ((world_exact p t revoked w).mp hw).1

/-- Exact membership oracle interface. It can be implemented by a verified
    hash index, bitset or any other representation. The interface does not
    prove that a particular concrete bitset implementation meets it. -/
def indexedApplicable {W : Type} (xs : List W) (has : W → Bool)
    (envHas : List W → W → Bool) : FiniteAsset W → Bool
  | .pass e | .fail e => !xs.isEmpty && xs.all (envHas e)
  | .hold a b => has a && has b
  | .inconsistent e => xs.all (envHas e)

theorem indexedApplicable_eq {W : Type} [BEq W] (xs : List W)
    (has : W → Bool) (envHas : List W → W → Bool)
    (hx : ∀ w, has w = xs.contains w)
    (he : ∀ e w, envHas e w = e.contains w) (a : FiniteAsset W) :
    indexedApplicable xs has envHas a = applicableCheck xs a := by
  have heq : ∀ e, envHas e = fun w => e.contains w := fun e => funext (he e)
  cases a <;> simp [indexedApplicable, applicableCheck, subset, hx, heq]

/-- The result equals reusable, not merely its selected verdict. -/
def fastReusable (p : Policy) (xs : List World) (t : Nat) (actor : String)
    (c : Certified p) (baseOK : Bool) (has : World → Bool)
    (envHas : List World → World → Bool) : Bool :=
  role p actor && grant p t "review" actor c.raw &&
    indexedApplicable xs has envHas c.a && fastMenu p xs baseOK

theorem fastReusable_eq (p : Policy) (xs : List World) (t : Nat) (actor : String)
    (c : Certified p) (baseOK : Bool) (has : World → Bool)
    (envHas : List World → World → Bool)
    (bound : baseOK = true → menuOK p p.base = true)
    (sub : ∀ w ∈ xs, w ∈ p.base)
    (hx : ∀ w, has w = xs.contains w)
    (he : ∀ e w, envHas e w = e.contains w) :
    fastReusable p xs t actor c baseOK has envHas = reusable p xs t actor c := by
  unfold fastReusable reusable
  rw [indexedApplicable_eq xs has envHas hx he c.a, fastMenu_eq p xs baseOK bound sub]

theorem fastReusable_preserves_menu_and_verdict
    (p : Policy) (xs : List World) (t : Nat) (actor : String)
    (c : Certified p) (baseOK : Bool) (has : World → Bool)
    (envHas : List World → World → Bool)
    (bound : baseOK = true → menuOK p p.base = true)
    (sub : ∀ w ∈ xs, w ∈ p.base)
    (hx : ∀ w, has w = xs.contains w)
    (he : ∀ e w, envHas e w = e.contains w)
    (ok : fastReusable p xs t actor c baseOK has envHas = true) :
    (∀ k ∈ p.menu, ∀ r, Meaning (possible xs) (goal (predicate k)) r ↔
        Meaning (possible (xs.map (project p.projection))) (goal (predicate k)) r) ∧
    c.a.toAsset.verdict = direct (xs.map (project p.projection)) (predicate p.criterion) := by
  rw [fastReusable_eq p xs t actor c baseOK has envHas bound sub hx he] at ok
  exact ⟨runtime_transports_menu xs t actor c ok, (reusable_exact xs t actor c ok).2.2⟩

/-- Direct side gets exactly the same menu hoist. -/
def fastDirectContext (p : Policy) (xs : List World) (baseOK : Bool) : Option Verdict :=
  if fastMenu p xs baseOK then some (direct (xs.map (project p.projection)) (predicate p.criterion)) else none

theorem fastDirectContext_eq (p : Policy) (xs : List World) (baseOK : Bool)
    (bound : baseOK = true → menuOK p p.base = true)
    (sub : ∀ w ∈ xs, w ∈ p.base) :
    fastDirectContext p xs baseOK = directContext p xs := by
  unfold fastDirectContext directContext
  rw [fastMenu_eq p xs baseOK bound sub]

/-- Exact disagreement condition, with the target rebuilt as xs.map f. -/
def Bad (p : Policy) (w : World) : Prop :=
  ∃ k ∈ p.menu, predicate k w ≠ predicate k (project p.projection w)

theorem menu_no_bad (p : Policy) (xs : List World) :
    menuOK p xs = true ↔ p.menu.contains p.criterion = true ∧
      ∀ w ∈ xs, ¬ Bad p w := by
  cases h : p.projection with
  | identity => simp [menuOK, h, Bad, project]
  | sum =>
    simp only [menuOK, h, Bool.and_eq_true, List.all_eq_true, agreesCheck, beq_iff_eq, Bad]
    constructor
    · rintro ⟨hm, ha⟩
      refine ⟨hm, ?_⟩
      intro w hw hb
      obtain ⟨k,hk,hneq⟩ := hb
      exact hneq (ha k hk w hw)
    · rintro ⟨hm,ha⟩
      refine ⟨hm, ?_⟩
      intro k hk w hw
      apply Classical.byContradiction
      intro hn
      exact ha w hw ⟨k,hk,hn⟩

/-! ## Exact delta semantics (membership-level, independent of representation) -/
def Sub {W : Type} (x e : W → Prop) : Prop := ∀ w, x w → e w
def Added {W : Type} (x y : W → Prop) : W → Prop := fun w => y w ∧ ¬ x w
def Removed {W : Type} (x y : W → Prop) : W → Prop := fun w => x w ∧ ¬ y w

theorem subset_delta_iff {W : Type} (x y e : W → Prop) (old : Sub x e) :
    Sub y e ↔ Sub (Added x y) e := by
  classical
  constructor
  · intro h w hw
    exact h w hw.1
  · intro h w hw
    by_cases hx : x w
    · exact old w hx
    · exact h w ⟨hw,hx⟩

theorem envelope_delta_iff {W : Type} (x y e : W → Prop) (old : Sub x e) :
    ((∃ w, y w) ∧ Sub y e) ↔ ((∃ w, y w) ∧ Sub (Added x y) e) := by
  rw [subset_delta_iff x y e old]

theorem witness_delta_iff {W : Type} (x y : W → Prop) (a b : W)
    (ha : x a) (hb : x b) :
    (y a ∧ y b) ↔ (¬ Removed x y a ∧ ¬ Removed x y b) := by
  classical
  constructor
  · rintro ⟨hya,hyb⟩
    exact ⟨fun h => h.2 hya, fun h => h.2 hyb⟩
  · rintro ⟨hna,hnb⟩
    exact ⟨Classical.byContradiction (fun h => hna ⟨ha,h⟩),
      Classical.byContradiction (fun h => hnb ⟨hb,h⟩)⟩

theorem no_bad_delta_iff {W : Type} (x y bad : W → Prop)
    (old : ∀ w, x w → ¬ bad w) :
    (∀ w, y w → ¬ bad w) ↔ (∀ w, Added x y w → ¬ bad w) :=
  subset_delta_iff x y (fun w => ¬ bad w) old

/-- Indexed direct verdicts must receive the same advantage: the two flags
    can be supplied by exact bit intersections or maintained counts. -/
def directFromFlags (pos neg : Bool) : Verdict :=
  if pos then if neg then .hold else .pass
  else if neg then .fail else .inconsistent

theorem directFlags_eq {W : Type} (xs : List W) (g : W → Bool)
    (pos neg : Bool) (hp : pos = xs.any g)
    (hn : neg = xs.any (fun w => !(g w))) :
    directFromFlags pos neg = direct xs g := by
  rw [hp, hn]
  rfl

/-- Generalized cost condition: charge both setups, each hit, and each miss.
    dHit and dMiss are costs of the strongest permitted direct comparator.
    Nat arithmetic models exact nonnegative abstract cost units. -/
def DirectTotal (setup hits misses dHit dMiss : Nat) : Nat :=
  setup + hits*dHit + misses*dMiss

def ReuseTotal (setup hits misses hitCost attempt fallback : Nat) : Nat :=
  setup + hits*hitCost + misses*(attempt+fallback)

theorem saving_same_fallback_iff
    (sD sR hits misses dHit dMiss hitCost attempt : Nat) :
    ReuseTotal sR hits misses hitCost attempt dMiss < DirectTotal sD hits misses dHit dMiss ↔
      sR + hits*hitCost + misses*attempt < sD + hits*dHit := by
  simp only [ReuseTotal, DirectTotal, Nat.mul_add]
  omega

#print axioms fastMenu_eq
#print axioms fastMenu_worlds_eq
#print axioms indexedApplicable_eq
#print axioms fastReusable_eq
#print axioms fastReusable_preserves_menu_and_verdict
#print axioms fastDirectContext_eq
#print axioms menu_no_bad
#print axioms subset_delta_iff
#print axioms envelope_delta_iff
#print axioms witness_delta_iff
#print axioms no_bad_delta_iff
#print axioms directFlags_eq
#print axioms saving_same_fallback_iff

end AssetPerformance
