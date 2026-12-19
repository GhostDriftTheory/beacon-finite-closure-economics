/-
Private research companion to the pinned 2026-12-18 lifecycle verifier.
Exact Std.HashSet indices; no change to upstream sources.
-/
import AssetPerformance
import Std.Data.HashSet.Lemmas

namespace IndexedLifecycle
open Lean AssuranceEconomics AssetLifecycle IndependentAssetReview LifecycleRuntime AssetPerformance

def sets (xs : List World) : Std.HashSet World := Std.HashSet.ofList xs

theorem sets_contains (xs : List World) (w : World) :
    (sets xs).contains w = xs.contains w := by
  simp [sets]

def compileApplicable (a : FiniteAsset World) : List World → Bool :=
  match a with
  | .pass e | .fail e =>
    let es := sets e
    fun xs => !xs.isEmpty && xs.all es.contains
  | .hold y n => fun xs => xs.contains y && xs.contains n
  | .inconsistent e =>
    let es := sets e
    fun xs => xs.all es.contains

theorem compileApplicable_eq (a : FiniteAsset World) (xs : List World) :
    compileApplicable a xs = applicableCheck xs a := by
  have he : ∀ e : List World, (sets e).contains = e.contains := fun e => funext (sets_contains e)
  cases a <;> simp only [compileApplicable, applicableCheck, subset, he]

def active (t : Nat) (revoked : List String) (e : Evidence) : Bool :=
  decide (e.fromTick ≤ t ∧ t < e.untilTick) && !revoked.contains e.id

def compileSupport (e : Evidence) : Evidence × Std.HashSet World := (e, sets e.allowed)

def activeIndexed (t : Nat) (revoked : List String) (is : List (Evidence × Std.HashSet World)) :
    List (Std.HashSet World) :=
  (is.filter fun i => active t revoked i.1).map Prod.snd

theorem indexed_supports_all (es : List Evidence) (t : Nat) (revoked : List String) (w : World) :
    (activeIndexed t revoked (es.map compileSupport)).all (fun i => i.contains w) =
      (es.filter (active t revoked)).all (fun e => e.allowed.contains w) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    by_cases h : active t revoked e = true
    · simp [activeIndexed, compileSupport, h, sets_contains] at *
      simpa using congrArg (fun b => e.allowed.contains w && b) ih
    · simpa [activeIndexed, compileSupport, h] using ih

def compileWorlds (p : Policy) : Nat → List String → List World :=
  let ix := p.supports.map compileSupport
  fun t revoked =>
    let liveIdx := activeIndexed t revoked ix
    p.base.filter fun w => liveIdx.all (fun i => i.contains w)

theorem compileWorlds_eq (p : Policy) (t : Nat) (revoked : List String) :
    compileWorlds p t revoked = worlds p t revoked := by
  unfold compileWorlds worlds supportedWorlds live
  simp only [List.all_map]
  congr 1
  funext w
  exact indexed_supports_all p.supports t revoked w

def truthIndex (base : List World) (g : World → Bool) : Std.HashSet World :=
  sets (base.filter g)

theorem truthIndex_exact (base : List World) (g : World → Bool) (w : World)
    (hw : w ∈ base) : (truthIndex base g).contains w = g w := by
  apply Bool.eq_iff_iff.mpr
  simp [truthIndex, sets_contains, List.contains_iff_mem, List.mem_filter, hw]

theorem singleton_menu (p : Policy) (xs : List World) :
    menuOK p xs = (p.menu.contains p.criterion && xs.all (fun w => menuOK p [w])) := by
  apply Bool.eq_iff_iff.mpr
  rw [menu_no_bad]
  simp only [Bool.and_eq_true, List.all_eq_true, menu_no_bad]
  constructor
  · rintro ⟨hm,h⟩
    refine ⟨hm, ?_⟩
    intro w hw
    exact ⟨hm, fun v hv => by
      have he : v = w := by simpa using hv
      subst v
      exact h w hw⟩
  · rintro ⟨hm,h⟩
    exact ⟨hm, fun w hw => (h w hw).2 w (by simp)⟩

def compileMenu (p : Policy) : List World → Bool :=
  if menuOK p p.base then fun _ => true
  else
    let ix := truthIndex p.base (fun w => menuOK p [w])
    fun xs => p.menu.contains p.criterion && xs.all ix.contains

theorem compileMenu_eq (p : Policy) (xs : List World) (sub : ∀ w ∈ xs, w ∈ p.base) :
    compileMenu p xs = menuOK p xs := by
  unfold compileMenu
  split
  · rename_i h
    exact (base_menu_stable p xs sub h).symm
  · rw [singleton_menu p xs]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, List.all_eq_true]
    constructor <;> rintro ⟨hm,h⟩ <;> refine ⟨hm, ?_⟩ <;> intro w hw
    · have hh := h w hw
      rwa [truthIndex_exact p.base _ w (sub w hw)] at hh
    · rw [truthIndex_exact p.base _ w (sub w hw)]
      exact h w hw

def compileDirect (p : Policy) : List World → Verdict :=
  let pos := truthIndex p.base (fun w => predicate p.criterion (project p.projection w))
  fun xs => direct xs pos.contains

theorem compileDirect_eq (p : Policy) (xs : List World)
    (sub : ∀ w ∈ xs, w ∈ p.base) :
    compileDirect p xs = direct (xs.map (project p.projection)) (predicate p.criterion) := by
  unfold compileDirect direct
  simp only [List.any_map]
  have hp : xs.any (truthIndex p.base (fun w => predicate p.criterion (project p.projection w))).contains =
      xs.any (fun w => predicate p.criterion (project p.projection w)) := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true]
    constructor <;> rintro ⟨w,hw,h⟩ <;> refine ⟨w,hw,?_⟩
    · rwa [truthIndex_exact p.base _ w (sub w hw)] at h
    · rw [truthIndex_exact p.base _ w (sub w hw)]
      exact h
  have hn : xs.any (fun w => !(truthIndex p.base (fun w => predicate p.criterion (project p.projection w))).contains w) =
      xs.any (fun w => !predicate p.criterion (project p.projection w)) := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true]
    constructor <;> rintro ⟨w,hw,h⟩ <;> refine ⟨w,hw,?_⟩
    · rwa [truthIndex_exact p.base _ w (sub w hw)] at h
    · rw [truthIndex_exact p.base _ w (sub w hw)]
      exact h
  rw [hp, hn]
  rfl

def indexedReusable (p : Policy) (c : Certified p) : List World → Nat → String → Bool :=
  let app := compileApplicable c.a
  let menu := compileMenu p
  fun xs t actor => role p actor && grant p t "review" actor c.raw && app xs && menu xs

theorem indexedReusable_eq (p : Policy) (c : Certified p) (xs : List World)
    (t : Nat) (actor : String) (sub : ∀ w ∈ xs, w ∈ p.base) :
    indexedReusable p c xs t actor = reusable p xs t actor c := by
  unfold indexedReusable reusable
  rw [compileApplicable_eq, compileMenu_eq p xs sub]

def indexedDirectQualified (p : Policy) : Nat → String → String → List World → Option Verdict :=
  let menu := compileMenu p
  let decide := compileDirect p
  fun tick actor raw xs =>
    if role p actor && grant p tick "review" actor raw && menu xs then some (decide xs)
    else none

theorem indexedDirectQualified_eq (p : Policy) (tick : Nat) (actor raw : String)
    (xs : List World) (sub : ∀ w ∈ xs, w ∈ p.base) :
    indexedDirectQualified p tick actor raw xs = directQualified p tick actor raw xs := by
  unfold indexedDirectQualified directQualified directContext
  rw [compileMenu_eq p xs sub, compileDirect_eq p xs sub]
  cases hr : role p actor <;> cases hg : grant p tick "review" actor raw <;> simp [hr,hg]

def currentIndexed {p : Policy} (s : State p) : Bool :=
  match s.asset with
  | none => false
  | some c => indexedReusable p c (compileWorlds p s.tick s.revoked) s.tick s.reviewer

theorem currentIndexed_eq {p : Policy} (s : State p) : currentIndexed s = s.current := by
  cases h : s.asset with
  | none => simp [currentIndexed,State.current,h]
  | some c =>
    simp only [currentIndexed,State.current,h]
    rw [compileWorlds_eq]
    apply indexedReusable_eq
    intro w hw
    exact ((world_exact p s.tick s.revoked w).mp hw).1

#print axioms sets_contains
#print axioms compileApplicable_eq
#print axioms indexed_supports_all
#print axioms compileWorlds_eq
#print axioms truthIndex_exact
#print axioms singleton_menu
#print axioms compileMenu_eq
#print axioms compileDirect_eq
#print axioms indexedReusable_eq
#print axioms indexedDirectQualified_eq
#print axioms currentIndexed_eq
end IndexedLifecycle

namespace IndexedLifecycle
open Lean AssuranceEconomics AssetLifecycle IndependentAssetReview LifecycleRuntime AssetPerformance

/-- Ordered activity bits, not evidence IDs or a lossy digest. Duplicate IDs
    and duplicate support rows do not cause accidental cache aliasing. -/
def contextKey (p : Policy) (t : Nat) (revoked : List String) : List Bool :=
  p.supports.map (active t revoked)

theorem filter_eq_of_map_eq {A : Type} (xs : List A) (f g : A → Bool)
    (h : xs.map f = xs.map g) : xs.filter f = xs.filter g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hh := List.cons.inj h
    simp [List.filter_cons, hh.1, ih hh.2]

theorem contextKey_worlds_eq (p : Policy) (t u : Nat) (r s : List String)
    (h : contextKey p t r = contextKey p u s) :
    worlds p t r = worlds p u s := by
  have he := filter_eq_of_map_eq p.supports (active t r) (active u s) h
  unfold worlds live
  change supportedWorlds p.base ((p.supports.filter (active t r)).map _) =
    supportedWorlds p.base ((p.supports.filter (active u s)).map _)
  rw [he]

/-- Direct and reuse paths may memoize the numerical result or applicability
    using the same key; authority is deliberately checked outside that cache. -/
theorem key_reuse_app_eq (p : Policy) (t u : Nat) (r s : List String)
    (a : FiniteAsset World) (h : contextKey p t r = contextKey p u s) :
    applicableCheck (worlds p t r) a = applicableCheck (worlds p u s) a := by
  rw [contextKey_worlds_eq p t u r s h]

theorem key_direct_context_eq (p : Policy) (t u : Nat) (r s : List String)
    (h : contextKey p t r = contextKey p u s) :
    directContext p (worlds p t r) = directContext p (worlds p u s) := by
  rw [contextKey_worlds_eq p t u r s h]

#print axioms filter_eq_of_map_eq
#print axioms contextKey_worlds_eq
#print axioms key_reuse_app_eq
#print axioms key_direct_context_eq
end IndexedLifecycle
