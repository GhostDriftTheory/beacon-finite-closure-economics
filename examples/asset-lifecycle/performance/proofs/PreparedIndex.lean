/- Explicit value-level preparation. Unlike curried wrappers, these concrete
data objects can be retained across requests. -/
import IndexedLifecycle
namespace PreparedIndex
open Lean AssuranceEconomics AssetLifecycle IndependentAssetReview LifecycleRuntime IndexedLifecycle

structure WorldIndex (p : Policy) where
  rows : List (Evidence × Std.HashSet World)
  exact : rows = p.supports.map compileSupport

@[noinline] def prepareWorlds (p : Policy) : WorldIndex p := ⟨p.supports.map compileSupport,rfl⟩

def worldQuery {p : Policy} (ix : WorldIndex p) (t : Nat) (r : List String) : List World :=
  let active := activeIndexed t r ix.rows
  p.base.filter fun w => active.all (fun i => i.contains w)

theorem worldQuery_eq {p : Policy} (ix : WorldIndex p) (t : Nat) (r : List String) :
    worldQuery ix t r = worlds p t r := by
  unfold worldQuery
  rw [ix.exact]
  exact compileWorlds_eq p t r

inductive AppIndex where
  | envelope (nonempty : Bool) (members : Std.HashSet World)
  | witness (a b : World)

@[noinline] def prepareApp (a : FiniteAsset World) : AppIndex :=
  match a with
  | .pass e | .fail e => .envelope true (sets e)
  | .inconsistent e => .envelope false (sets e)
  | .hold a b => .witness a b

def appQuery (ix : AppIndex) (xs : List World) : Bool :=
  match ix with
  | .envelope nonempty members =>
    (!nonempty || !xs.isEmpty) && xs.all members.contains
  | .witness a b => xs.contains a && xs.contains b

theorem appQuery_eq (a : FiniteAsset World) (xs : List World) :
    appQuery (prepareApp a) xs = applicableCheck xs a := by
  have he : ∀ e : List World, (sets e).contains = e.contains := fun e => funext (sets_contains e)
  cases a <;> simp only [prepareApp,appQuery,applicableCheck,subset,he,
    Bool.not_true, Bool.false_or, Bool.not_false, Bool.true_or, Bool.true_and]

inductive MenuIndex where
  | allGood
  | restricted (present : Bool) (members : Std.HashSet World)

@[noinline] def prepareMenu (p : Policy) : MenuIndex :=
  if menuOK p p.base then .allGood
  else .restricted (p.menu.contains p.criterion) (truthIndex p.base (fun w => menuOK p [w]))

def menuQuery (ix : MenuIndex) (xs : List World) : Bool :=
  match ix with
  | .allGood => true
  | .restricted present members => present && xs.all members.contains

theorem menuQuery_eq (p : Policy) (xs : List World) (sub : ∀ w ∈ xs, w ∈ p.base) :
    menuQuery (prepareMenu p) xs = menuOK p xs := by
  rw [← compileMenu_eq p xs sub]
  unfold prepareMenu compileMenu
  split <;> rfl

@[noinline] def prepareDirect (p : Policy) : Std.HashSet World :=
  truthIndex p.base (fun w => predicate p.criterion (project p.projection w))

def directQuery (ix : Std.HashSet World) (xs : List World) : Verdict := direct xs ix.contains

theorem directQuery_eq (p : Policy) (xs : List World) (sub : ∀ w ∈ xs, w ∈ p.base) :
    directQuery (prepareDirect p) xs = direct (xs.map (project p.projection)) (predicate p.criterion) :=
  compileDirect_eq p xs sub

theorem prepared_reusable_eq (p : Policy) (xs : List World) (t : Nat) (actor : String)
    (c : Certified p) (sub : ∀ w ∈ xs, w ∈ p.base) :
    (role p actor && grant p t "review" actor c.raw &&
      appQuery (prepareApp c.a) xs && menuQuery (prepareMenu p) xs) = reusable p xs t actor c := by
  rw [appQuery_eq,menuQuery_eq p xs sub]
  rfl

#print axioms worldQuery_eq
#print axioms appQuery_eq
#print axioms menuQuery_eq
#print axioms directQuery_eq
#print axioms prepared_reusable_eq
end PreparedIndex
