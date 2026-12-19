/- Both comparators may exploit a proof that a result is constant on the full
   declared base. No asset-exclusive advantage is attributed to this. -/
import PreparedIndex
namespace UniformIndex
open Lean AssuranceEconomics AssetLifecycle IndependentAssetReview LifecycleRuntime IndexedLifecycle PreparedIndex

theorem any_false_subset {A : Type} (g : A → Bool) (base xs : List A)
    (sub : ∀ w ∈ xs, w ∈ base) (h : base.any g = false) :
    xs.any g = false :=
  List.any_eq_false.mpr (fun w hw => List.any_eq_false.mp h w (sub w hw))

theorem uniform_direct (base xs : List World) (g : World → Bool)
    (sub : ∀ w ∈ xs, w ∈ base) :
    (if xs.isEmpty then Verdict.inconsistent
     else match direct base g with
          | .pass => .pass
          | .fail => .fail
          | _ => direct xs g) = direct xs g := by
  cases hx : xs with
  | nil => rfl
  | cons w ws =>
    have sne : xs.isEmpty = false := by simp [hx]
    cases hp : base.any g <;> cases hn : base.any (fun w => !g w)
    · simp [direct,sne,hp,hn]
    · have h0 := any_false_subset g base xs sub hp
      have h1 : xs.any (fun w => !g w) = true := by
        have hgw := List.any_eq_false.mp hp w (sub w (by simp [hx]))
        exact List.any_eq_true.mpr ⟨w,by simp [hx],by simp [hgw]⟩
      rw [hx] at h0 h1
      simp only [direct,List.isEmpty_cons,Bool.false_eq_true,if_false,if_true,hp,hn,h0,h1]
    · have h0 := any_false_subset (fun w => !g w) base xs sub hn
      have h1 : xs.any g = true := by
        have hgw := List.any_eq_false.mp hn w (sub w (by simp [hx]))
        exact List.any_eq_true.mpr ⟨w,by simp [hx],by simpa using hgw⟩
      rw [hx] at h0 h1
      simp only [direct,List.isEmpty_cons,Bool.false_eq_true,if_false,if_true,hp,hn,h0,h1]
    · simp [direct,sne,hp,hn]

inductive ScanIndex where
  | constant (v : Verdict)
  | scan

@[noinline] def prepareScan (p : Policy) : ScanIndex :=
  match direct (p.base.map (project p.projection)) (predicate p.criterion) with
  | .pass => .constant .pass
  | .fail => .constant .fail
  | _ => .scan

def scanQuery (p : Policy) (ix : ScanIndex) (xs : List World) : Verdict :=
  if xs.isEmpty then .inconsistent
  else match ix with
  | .constant v => v
  | .scan => direct (xs.map (project p.projection)) (predicate p.criterion)

theorem scanQuery_eq (p : Policy) (xs : List World) (sub : ∀ w ∈ xs, w ∈ p.base) :
    scanQuery p (prepareScan p) xs =
    direct (xs.map (project p.projection)) (predicate p.criterion) := by
  have hsub : ∀ w ∈ xs.map (project p.projection), w ∈ p.base.map (project p.projection) := by
    intro w hw
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hw
    exact List.mem_map.mpr ⟨v,sub v hv,rfl⟩
  have h := uniform_direct (p.base.map (project p.projection)) (xs.map (project p.projection))
      (predicate p.criterion) hsub
  cases hv : direct (p.base.map (project p.projection)) (predicate p.criterion) <;>
    simp [scanQuery,prepareScan,hv] at h ⊢ <;> exact h

inductive BoundApp where
  | nonempty
  | indexed (ix : AppIndex)

@[noinline] def prepareBoundApp (p : Policy) (a : FiniteAsset World) : BoundApp :=
  let ix := prepareApp a
  match a with
  | .pass _ | .fail _ => if appQuery ix p.base then .nonempty else .indexed ix
  | _ => .indexed ix

def boundAppQuery (ix : BoundApp) (xs : List World) : Bool :=
  match ix with
  | .nonempty => !xs.isEmpty
  | .indexed i => appQuery i xs

theorem boundAppQuery_eq (p : Policy) (a : FiniteAsset World) (xs : List World)
    (sub : ∀ w ∈ xs, w ∈ p.base) :
    boundAppQuery (prepareBoundApp p a) xs = applicableCheck xs a := by
  have monotone (e : List World) (h : subset p.base e = true) : subset xs e = true :=
    (subset_iff xs e).mpr (fun w hw => (subset_iff p.base e).mp h w (sub w hw))
  cases a with
  | pass e =>
    by_cases h : applicableCheck p.base (.pass e) = true
    · have he : subset p.base e = true := (Bool.and_eq_true _ _).mp h |>.2
      simp only [prepareBoundApp,appQuery_eq,h,if_pos rfl,boundAppQuery]
      simp [applicableCheck,monotone e he]
    · simp [prepareBoundApp,appQuery_eq,h,boundAppQuery]
  | fail e =>
    by_cases h : applicableCheck p.base (.fail e) = true
    · have he : subset p.base e = true := (Bool.and_eq_true _ _).mp h |>.2
      simp only [prepareBoundApp,appQuery_eq,h,if_pos rfl,boundAppQuery]
      simp [applicableCheck,monotone e he]
    · simp [prepareBoundApp,appQuery_eq,h,boundAppQuery]
  | hold a b => simpa only [prepareBoundApp,boundAppQuery] using appQuery_eq (.hold a b) xs
  | inconsistent e => simpa only [prepareBoundApp,boundAppQuery] using appQuery_eq (.inconsistent e) xs

#print axioms any_false_subset
#print axioms uniform_direct
#print axioms scanQuery_eq
#print axioms boundAppQuery_eq
end UniformIndex
