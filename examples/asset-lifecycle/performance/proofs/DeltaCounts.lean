/- Exact count-based rematerialization for changes in active evidence.
This models counts mathematically; efficient mutable arrays/counters require
a representation invariant and are not implied by these theorems. -/
import IndexedLifecycle
namespace DeltaCounts
open Lean AssuranceEconomics AssetLifecycle IndependentAssetReview LifecycleRuntime IndexedLifecycle

def countWhere {A : Type} (f : A → Bool) : List A → Nat
  | [] => 0
  | e::es => (if f e then 1 else 0) + countWhere f es

theorem count_append {A : Type} (f : A → Bool) (xs ys : List A) :
    countWhere f (xs++ys) = countWhere f xs + countWhere f ys := by
  induction xs with
  | nil => simp [countWhere]
  | cons e es ih => simp [countWhere,ih,Nat.add_assoc]

theorem count_zero_iff {A : Type} (f : A → Bool) (xs : List A) :
    countWhere f xs = 0 ↔ ∀ a ∈ xs, f a = false := by
  induction xs with
  | nil => simp [countWhere]
  | cons a as ih =>
    cases h : f a <;> simp [countWhere,h,ih] <;> omega

/-- All old contributions partition into unchanged and removed. The new
    contributions consist of the unchanged and added. Natural subtraction
    is exact (no saturation), since every removed contribution was present. -/
def updateCount (old removed added : Nat) : Nat := old-removed+added

theorem count_removal_safe {A : Type} (f : A → Bool) (same removed : List A) :
    countWhere f removed ≤ countWhere f (same++removed) := by
  rw [count_append]
  omega

theorem update_exact {A : Type} (f : A → Bool) (same removed added : List A) :
    updateCount (countWhere f (same++removed)) (countWhere f removed) (countWhere f added) =
      countWhere f (same++added) := by
  rw [count_append f same removed,count_append f same added]
  unfold updateCount
  omega

def blockers (es : List Evidence) (w : World) : Nat :=
  countWhere (fun e => !e.allowed.contains w) es

theorem zero_blockers_iff (es : List Evidence) (w : World) :
    blockers es w = 0 ↔ ∀ e ∈ es, w ∈ e.allowed := by
  simp [blockers,count_zero_iff,List.contains_iff_mem]

theorem worlds_blocker_iff (p : Policy) (tick : Nat) (revoked : List String) (w : World) :
    w ∈ worlds p tick revoked ↔ w ∈ p.base ∧ blockers (live p tick revoked) w = 0 := by
  rw [world_exact,zero_blockers_iff]

theorem change_blocker_exact (same removed added : List Evidence) (w : World) :
    updateCount (blockers (same++removed) w) (blockers removed w) (blockers added w) =
      blockers (same++added) w :=
  update_exact _ same removed added

/-- Both direct truth flags can be read from count positivity. -/
theorem count_positive_iff {A : Type} (f : A → Bool) (xs : List A) :
    0 < countWhere f xs ↔ xs.any f = true := by
  induction xs with
  | nil => simp [countWhere]
  | cons a as ih =>
    cases h : f a <;> simp [countWhere,h,ih] <;> omega

theorem direct_count_eq {A : Type} (g : A → Bool) (xs : List A) :
    AssetPerformance.directFromFlags (decide (0 < countWhere g xs))
      (decide (0 < countWhere (fun w => !g w) xs)) = direct xs g := by
  apply AssetPerformance.directFlags_eq
  · apply Bool.eq_iff_iff.mpr
    simp [count_positive_iff]
  · apply Bool.eq_iff_iff.mpr
    simp [count_positive_iff]

#print axioms count_append
#print axioms count_zero_iff
#print axioms count_removal_safe
#print axioms update_exact
#print axioms zero_blockers_iff
#print axioms worlds_blocker_iff
#print axioms change_blocker_exact
#print axioms count_positive_iff
#print axioms direct_count_eq
end DeltaCounts

namespace DeltaCounts
open Lean AssuranceEconomics AssetLifecycle IndependentAssetReview LifecycleRuntime IndexedLifecycle

/-- Counts of current worlds outside a specific certified envelope. -/
def outsideCount (xs e : List World) : Nat := countWhere (fun w => !e.contains w) xs

theorem outside_zero_iff (xs e : List World) :
    outsideCount xs e = 0 ↔ subset xs e = true := by
  simp [outsideCount,count_zero_iff,subset,List.all_eq_true]

def countApplicable (xs : List World) : FiniteAsset World → Bool
  | .pass e | .fail e => !xs.isEmpty && decide (outsideCount xs e = 0)
  | .hold a b => decide (0 < countWhere (fun w => w == a) xs) &&
      decide (0 < countWhere (fun w => w == b) xs)
  | .inconsistent e => decide (outsideCount xs e = 0)

theorem countApplicable_eq (xs : List World) (a : FiniteAsset World) :
    countApplicable xs a = applicableCheck xs a := by
  have hz (e : List World) : decide (outsideCount xs e = 0) = subset xs e :=
    Bool.eq_iff_iff.mpr (by simp [outside_zero_iff])
  have hw (w : World) : decide (0 < countWhere (fun v => v == w) xs) = xs.contains w := by
    apply Bool.eq_iff_iff.mpr
    simp [count_positive_iff,List.any_eq_true,List.contains_iff_mem]
  cases a <;> simp only [countApplicable,applicableCheck,hz,hw]

def badCount (p : Policy) (xs : List World) : Nat :=
  countWhere (fun w => !menuOK p [w]) xs

theorem menu_count_iff (p : Policy) (xs : List World) :
    menuOK p xs = true ↔ p.menu.contains p.criterion = true ∧ badCount p xs = 0 := by
  rw [singleton_menu p xs]
  simp [badCount,count_zero_iff,List.all_eq_true]

/-- Exactness includes the distinct acceptance of a provided asset: equal
    verdicts alone are insufficient. -/
theorem counter_reusable_eq (p : Policy) (xs : List World) (t : Nat)
    (actor : String) (c : Certified p) :
    (role p actor && grant p t "review" actor c.raw &&
      countApplicable xs c.a && (p.menu.contains p.criterion && decide (badCount p xs = 0))) =
    reusable p xs t actor c := by
  have hm : (p.menu.contains p.criterion && decide (badCount p xs = 0)) = menuOK p xs := by
    apply Bool.eq_iff_iff.mpr
    simp [menu_count_iff]
  simp only [countApplicable_eq,hm,reusable]

-- Small regression counterexamples, checked by reduction rather than runtime shortcuts.
theorem same_pass_old_envelope_invalid :
    direct [(1,1),(2,2)] (predicate .total) = .pass ∧
    applicableCheck [(1,1),(2,2)] (.pass [(1,1)]) = false := by decide

theorem same_hold_old_witness_invalid :
    direct [(2,2),(4,4)] (predicate .total) = .hold ∧
    applicableCheck [(2,2),(4,4)] (.hold (1,1) (4,4)) = false := by decide

theorem empty_never_pass :
    applicableCheck ([] : List World) (.pass [(1,1)]) = false ∧
    direct ([] : List World) (predicate .total) = .inconsistent := by decide

#print axioms outside_zero_iff
#print axioms countApplicable_eq
#print axioms menu_count_iff
#print axioms counter_reusable_eq
#print axioms same_pass_old_envelope_invalid
#print axioms same_hold_old_witness_invalid
#print axioms empty_never_pass
end DeltaCounts
