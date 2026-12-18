/-
Copyright © 2026 AI Assurance, Inc. All rights reserved.
No patent license is granted by this publication. No copyright license is granted
beyond rights required by applicable law or GitHub's Terms of Service.

Synthetic research example: no production integration, external authorization,
cryptographic authentication or audit certification. The numerical universe,
policies and events are explicitly declared. See the repository README.
-/
import AssuranceEconomics
import Lean


/-! ## FiniteBridge -/
namespace IndependentAssetReview
open AssuranceEconomics
open AssetLifecycle

def possible {W : Type} (xs : List W) : W → Prop := fun w => w ∈ xs
def goal {W : Type} (g : W → Bool) : W → Prop := fun w => g w = true

def subset {W : Type} [BEq W] (xs ys : List W) : Bool :=
  xs.all (fun w => ys.contains w)

theorem subset_iff {W : Type} [BEq W] [LawfulBEq W] (xs ys : List W) :
    subset xs ys = true ↔ ∀ w, possible xs w → possible ys w := by
  simp [subset, possible, List.all_eq_true, List.contains_iff_mem]

theorem nonempty_iff {W : Type} (xs : List W) :
    (!xs.isEmpty) = true ↔ Complexity.Consistent (possible xs) := by
  cases xs <;> simp [Complexity.Consistent, possible]

def forwardCheck {W V : Type} [BEq V] (xs : List W) (ys : List V) (f : W → V) : Bool :=
  subset (xs.map f) ys

def coverCheck {W V : Type} [BEq V] (xs : List W) (ys : List V) (f : W → V) : Bool :=
  subset ys (xs.map f)

def agreesCheck {W V : Type} (xs : List W) (f : W → V) (g : W → Bool) (h : V → Bool) : Bool :=
  xs.all (fun w => g w == h (f w))

def portCheck {W V : Type} [BEq V] (xs : List W) (ys : List V) (f : W → V)
    (g : W → Bool) (h : V → Bool) : Bool :=
  forwardCheck xs ys f && coverCheck xs ys f && agreesCheck xs f g h

theorem portCheck_iff {W V : Type} [BEq V] [LawfulBEq V]
    (xs : List W) (ys : List V) (f : W → V) (g : W → Bool) (h : V → Bool) :
    portCheck xs ys f g h = true ↔ ExactPort (possible xs) (goal g) (possible ys) (goal h) f := by
  simp only [portCheck, Bool.and_eq_true, forwardCheck, coverCheck, subset_iff, agreesCheck, List.all_eq_true,
    beq_iff_eq, possible, goal, List.mem_map]
  constructor
  · rintro ⟨⟨hf, hc⟩, ha⟩
    exact ⟨fun w hw => hf _ ⟨w, hw, rfl⟩, hc, fun w hw => Bool.eq_iff_iff.mp (ha w hw)⟩
  · intro p
    exact ⟨⟨fun v ⟨w, hw, he⟩ => he ▸ p.forward w hw, p.cover⟩,
      fun w hw => Bool.eq_iff_iff.mpr (p.agrees w hw)⟩

def menuCheck {W V A : Type} [BEq V] (xs : List W) (ys : List V) (f : W → V)
    (cs : List A) (g : A → W → Bool) (h : A → V → Bool) : Bool :=
  forwardCheck xs ys f && coverCheck xs ys f &&
    cs.all (fun a => agreesCheck xs f (g a) (h a))

theorem menuCheck_iff {W V A : Type} [BEq V] [LawfulBEq V]
    (xs : List W) (ys : List V) (f : W → V)
    (cs : List A) (g : A → W → Bool) (h : A → V → Bool) (hne : cs ≠ []) :
    menuCheck xs ys f cs g h = true ↔
      ∀ a, a ∈ cs → ExactPort (possible xs) (goal (g a)) (possible ys) (goal (h a)) f := by
  simp only [menuCheck, Bool.and_eq_true, List.all_eq_true]
  constructor
  · rintro ⟨⟨hf,hc⟩, ha⟩ a hm
    exact (portCheck_iff xs ys f (g a) (h a)).mp
      (by simp [portCheck, hf, hc, ha a hm])
  · intro hp
    obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil cs hne
    have base := (portCheck_iff xs ys f (g a) (h a)).mpr (hp a ha)
    simp only [portCheck, Bool.and_eq_true] at base
    exact ⟨base.1, fun b hb =>
      (Bool.and_eq_true _ _).mp ((portCheck_iff xs ys f (g b) (h b)).mpr (hp b hb)) |>.2⟩

theorem menu_transports {W V A : Type} [BEq V] [LawfulBEq V]
    (xs : List W) (ys : List V) (f : W → V)
    (cs : List A) (g : A → W → Bool) (h : A → V → Bool)
    (hne : cs ≠ []) (ok : menuCheck xs ys f cs g h = true) :
    ∀ a ∈ cs, ∀ r, Meaning (possible xs) (goal (g a)) r ↔
      Meaning (possible ys) (goal (h a)) r := by
  let sourceGoal : {a // a ∈ cs} → W → Prop := fun a => goal (g a.val)
  let destGoal : {a // a ∈ cs} → V → Prop := fun a => goal (h a.val)
  have ports : ∀ a, ExactPort (possible xs) (sourceGoal a) (possible ys) (destGoal a) f :=
    fun a => (menuCheck_iff xs ys f cs g h hne).mp ok a.val a.property
  intro a ha r
  exact transport_all_candidates sourceGoal destGoal ports ⟨a,ha⟩ r

/-- Existence of a target predicate is equivalent to constancy on each fiber,
given exact image coverage. No injectivity assumption is needed. -/
theorem port_exists_iff_fiber {W V : Type} (p g : W → Prop) (q : V → Prop) (f : W → V)
    (forward : ∀ w, p w → q (f w)) (cover : ∀ v, q v → ∃ w, p w ∧ f w = v) :
    (∃ h : V → Prop, ExactPort p g q h f) ↔
      ∀ x y, p x → p y → f x = f y → (g x ↔ g y) := by
  constructor
  · rintro ⟨h, hp⟩ x y hx hy he
    exact (hp.agrees x hx).trans (he ▸ (hp.agrees y hy).symm)
  · intro fibers
    refine ⟨fun v => ∃ w, p w ∧ f w = v ∧ g w, forward, cover, ?_⟩
    intro x hx
    constructor
    · intro hg
      exact ⟨x, hx, rfl, hg⟩
    · rintro ⟨y, hy, he, hg⟩
      exact (fibers y x hy hx he).mp hg

inductive FiniteAsset (W : Type) where
  | pass (envelope : List W)
  | fail (envelope : List W)
  | hold (positive negative : W)
  | inconsistent (envelope : List W)

def FiniteAsset.toAsset {W : Type} : FiniteAsset W → Asset W
  | .pass e => .pass (possible e)
  | .fail e => .fail (possible e)
  | .hold p n => .hold p n
  | .inconsistent e => .inconsistent (possible e)

def intrinsicCheck {W : Type} (g : W → Bool) : FiniteAsset W → Bool
  | .pass e => e.all g
  | .fail e => e.all (fun w => !(g w))
  | .hold p n => g p && !(g n)
  | .inconsistent e => e.isEmpty

def applicableCheck {W : Type} [BEq W] (xs : List W) : FiniteAsset W → Bool
  | .pass e | .fail e => !xs.isEmpty && subset xs e
  | .hold p n => xs.contains p && xs.contains n
  | .inconsistent e => subset xs e

theorem intrinsicCheck_iff {W : Type} (g : W → Bool) (a : FiniteAsset W) :
    intrinsicCheck g a = true ↔ Intrinsic (goal g) a.toAsset := by
  cases a with
  | pass e => simp [intrinsicCheck, FiniteAsset.toAsset, Intrinsic, goal, possible, List.all_eq_true]
  | fail e => simp [intrinsicCheck, FiniteAsset.toAsset, Intrinsic, goal, possible, List.all_eq_true]
  | hold p n => simp [intrinsicCheck, FiniteAsset.toAsset, Intrinsic, goal]
  | inconsistent e =>
    cases e with
    | nil => simp [intrinsicCheck, FiniteAsset.toAsset, Intrinsic, Complexity.Consistent, possible]
    | cons w ws =>
      change false = true ↔ ¬ ∃ x, x ∈ w :: ws
      constructor
      · intro h; contradiction
      · intro h
        exact False.elim (h ⟨w, List.mem_cons_self⟩)

theorem applicableCheck_iff {W : Type} [BEq W] [LawfulBEq W] (xs : List W) (a : FiniteAsset W) :
    applicableCheck xs a = true ↔ Applicable (possible xs) a.toAsset := by
  cases a <;> simp only [applicableCheck, FiniteAsset.toAsset, Applicable, Bool.and_eq_true,
    nonempty_iff, subset_iff, List.contains_iff_mem, possible]

def direct {W : Type} (xs : List W) (g : W → Bool) : Verdict :=
  if xs.any g then
    if xs.any (fun w => !(g w)) then .hold else .pass
  else if xs.any (fun w => !(g w)) then .fail else .inconsistent

theorem direct_sound {W : Type} (xs : List W) (g : W → Bool) :
    Meaning (possible xs) (goal g) (direct xs g) := by
  unfold direct
  split <;> rename_i hp <;> split <;> rename_i hn
  · simp only [Meaning, Complexity.Undetermined, possible, goal]
    exact ⟨List.any_eq_true.mp hp, by simpa using List.any_eq_true.mp hn⟩
  · simp only [Meaning, Complexity.EstablishedPass, Complexity.Consistent, possible, goal]
    have h := List.any_eq_true.mp hp
    obtain ⟨w, hw, _⟩ := h
    exact ⟨⟨w, hw⟩, fun x hx => by
      have hh := List.any_eq_false.mp (Bool.eq_false_iff.mpr hn) x hx
      simpa using hh⟩
  · simp only [Meaning, Complexity.EstablishedFail, Complexity.Consistent, possible, goal]
    obtain ⟨w, hw, _⟩ := List.any_eq_true.mp hn
    exact ⟨⟨w, hw⟩, List.any_eq_false.mp (Bool.eq_false_iff.mpr hp)⟩
  · simp only [Meaning, Complexity.Consistent, possible]
    rintro ⟨w, hw⟩
    have hp' := List.any_eq_false.mp (Bool.eq_false_iff.mpr hp) w hw
    have hn' := List.any_eq_false.mp (Bool.eq_false_iff.mpr hn) w hw
    exact hp' (by simpa using hn')

theorem accepted_asset_sound {W V : Type} [BEq W] [LawfulBEq W] [BEq V] [LawfulBEq V]
    (xs : List W) (ys : List V) (f : W → V) (g : W → Bool) (h : V → Bool)
    (a : FiniteAsset W) (hi : intrinsicCheck g a = true)
    (ha : applicableCheck xs a = true) (hp : portCheck xs ys f g h = true) :
    Meaning (possible ys) (goal h) a.toAsset.verdict :=
  (transport_meaning ((portCheck_iff xs ys f g h).mp hp) _).mp
    (current_asset_sound a.toAsset ((intrinsicCheck_iff g a).mp hi) ((applicableCheck_iff xs a).mp ha))

def stageOf {W V : Type} [BEq W] [LawfulBEq W] [BEq V] [LawfulBEq V]
    (xs : List W) (ys : List V) (f : W → V) (g : W → Bool) (h : V → Bool)
    (a : FiniteAsset W) (hi : intrinsicCheck g a = true)
    (ha : applicableCheck xs a = true) (hp : portCheck xs ys f g h = true)
    (evidence authorized : Bool) : Stage W V Unit Unit :=
  { sourcePossible := possible xs, sourceGoal := goal g, destPossible := possible ys, destGoal := goal h,
    map := f, port := (portCheck_iff xs ys f g h).mp hp,
    plan := .reused a.toAsset ((intrinsicCheck_iff g a).mp hi) ((applicableCheck_iff xs a).mp ha) 0 0 0 0,
    newDuty := fun _ => False, nextOwner := fun _ => (), evidenceCurrent := evidence = true,
    authorized := authorized = true }

theorem stage_direct_equal {W V : Type} [BEq W] [LawfulBEq W] [BEq V] [LawfulBEq V]
    (xs : List W) (ys : List V) (f : W → V) (g : W → Bool) (h : V → Bool)
    (a : FiniteAsset W) (hi : intrinsicCheck g a = true)
    (ha : applicableCheck xs a = true) (hp : portCheck xs ys f g h = true)
    (evidence authorized : Bool) :
    a.toAsset.verdict = direct ys h :=
  stage_agrees_with_qualified_direct (stageOf xs ys f g h a hi ha hp evidence authorized)
    (direct ys h) (direct_sound ys h)

theorem stage_gate_exact {W V : Type} [BEq W] [LawfulBEq W] [BEq V] [LawfulBEq V]
    (xs : List W) (ys : List V) (f : W → V) (g : W → Bool) (h : V → Bool)
    (a : FiniteAsset W) (hi : intrinsicCheck g a = true)
    (ha : applicableCheck xs a = true) (hp : portCheck xs ys f g h = true)
    (evidence authorized : Bool) :
    (stageOf xs ys f g h a hi ha hp evidence authorized).eligible ↔
      (a.toAsset.verdict = .pass ∧ evidence = true ∧ authorized = true) :=
  stage_eligibility_exact _

/-- A whole declared menu factors through a given map precisely when every
candidate is constant on its fibers. The destination set must be the exact image. -/
theorem menu_port_exists_iff_fiber {W V A : Type} (p : W → Prop) (g : A → W → Prop)
    (q : V → Prop) (f : W → V)
    (forward : ∀ w, p w → q (f w)) (cover : ∀ v, q v → ∃ w, p w ∧ f w = v) :
    (∃ h : A → V → Prop, ∀ a, ExactPort p (g a) q (h a) f) ↔
      ∀ a x y, p x → p y → f x = f y → (g a x ↔ g a y) := by
  constructor
  · rintro ⟨h, ports⟩ a
    exact (port_exists_iff_fiber p (g a) q f forward cover).mp ⟨h a, ports a⟩
  · intro fibers
    refine ⟨fun a v => ∃ w, p w ∧ f w = v ∧ g a w, ?_⟩
    intro a
    refine ⟨forward, cover, ?_⟩
    intro x hx
    constructor
    · intro hg
      exact ⟨x, hx, rfl, hg⟩
    · rintro ⟨y, hy, he, hg⟩
      exact (fibers a y x hy hx he).mp hg

/-- The model treats identity, trust and representation binding as external
checked Booleans. No claim of authenticity follows from the theorem. -/
def qualifiedCheck {W V A : Type} [BEq W] [BEq V]
    (xs : List W) (ys : List V) (f : W → V)
    (cs : List A) (g : A → W → Bool) (h : A → V → Bool)
    (selected : A) (a : FiniteAsset W) (binding role : Bool) : Bool :=
  binding && role && intrinsicCheck (g selected) a && applicableCheck xs a &&
    menuCheck xs ys f cs g h

theorem qualifiedCheck_iff {W V A : Type}
    [BEq W] [LawfulBEq W] [BEq V] [LawfulBEq V]
    (xs : List W) (ys : List V) (f : W → V)
    (cs : List A) (g : A → W → Bool) (h : A → V → Bool)
    (selected : A) (a : FiniteAsset W) (binding role : Bool) (member : selected ∈ cs) :
    qualifiedCheck xs ys f cs g h selected a binding role = true ↔
      binding = true ∧ role = true ∧ Intrinsic (goal (g selected)) a.toAsset ∧
      Applicable (possible xs) a.toAsset ∧
      ∀ c ∈ cs, ExactPort (possible xs) (goal (g c)) (possible ys) (goal (h c)) f := by
  have hne : cs ≠ [] := by
    intro eq
    simp [eq] at member
  simp [qualifiedCheck, intrinsicCheck_iff, applicableCheck_iff, menuCheck_iff xs ys f cs g h hne, and_assoc]

theorem qualified_agrees {W V A : Type}
    [BEq W] [LawfulBEq W] [BEq V] [LawfulBEq V]
    (xs : List W) (ys : List V) (f : W → V)
    (cs : List A) (g : A → W → Bool) (h : A → V → Bool)
    (selected : A) (a : FiniteAsset W) (binding role : Bool)
    (member : selected ∈ cs) (ok : qualifiedCheck xs ys f cs g h selected a binding role = true) :
    a.toAsset.verdict = direct ys (h selected) := by
  obtain ⟨_, _, hi, ha, ports⟩ := (qualifiedCheck_iff xs ys f cs g h selected a binding role member).mp ok
  have meaningful := transport_current_asset (ports selected member) a.toAsset hi ha
  exact meaning_unique meaningful (direct_sound ys (h selected))

/-- Equal direct verdicts need not imply exact port predicate compatibility. -/
theorem equal_hold_not_exact :
    direct [false,true] id = .hold ∧ direct [false,true] Bool.not = .hold ∧
      ¬ ExactPort (possible [false,true]) (goal id) (possible [false,true]) (goal Bool.not) id := by
  refine ⟨by decide, by decide, ?_⟩
  intro h
  have h1 := h.agrees true (by change true ∈ [false,true]; decide)
  have h2 : goal id true := rfl
  have h3 := h1.mp h2
  contradiction

/-- The truth-vector of all declared candidates is an exact quotient on the
current possible worlds. This is about the declared candidate language only. -/
theorem signature_port {W A : Type} (p : W → Prop) (g : A → W → Bool) (a : A) :
    ExactPort p (goal (g a))
      (fun v : A → Bool => ∃ w, p w ∧ (fun b => g b w) = v)
      (fun v => v a = true) (fun w b => g b w) :=
  ⟨fun w hw => ⟨w, hw, rfl⟩, fun _ h => h, fun _ _ => Iff.rfl⟩

/-- Every exact map induces a partition at least as fine as the truth-vector
partition; identical outputs must give identical truth-vectors. -/
theorem exact_map_refines_signature {W V A : Type} (p : W → Prop) (g : A → W → Bool)
    (q : V → Prop) (h : A → V → Prop) (f : W → V)
    (ports : ∀ a, ExactPort p (goal (g a)) q (h a) f)
    (x y : W) (hx : p x) (hy : p y) (same : f x = f y) :
    (fun a => g a x) = (fun a => g a y) := by
  funext a
  apply Bool.eq_iff_iff.mpr
  exact ((ports a).agrees x hx).trans (same ▸ ((ports a).agrees y hy).symm)

end IndependentAssetReview


/-! ## LedgerBridge -/
namespace IndependentAssetReview
open AssuranceEconomics

/-- Executable reflection of the fixed-source ledger. Source origins are total
before enrollment, as in the public ledger. Authentication and grant decisions
are supplied separately. -/
structure BoolLedger (S O A G : Type) where
  anchor : A
  origin : S → G
  owner : S → O
  pending : S → Bool

def BoolLedger.toLedger {S O A G : Type} (l : BoolLedger S O A G) : Responsibility.Ledger S O A G :=
  ⟨l.anchor,l.origin,l.owner,fun i => l.pending i = true⟩

def review {S O A G : Type} (l : BoolLedger S O A G) (newDuty : S → Bool) : BoolLedger S O A G :=
  { l with pending := fun i => l.pending i || newDuty i }

def transfer {S O A G : Type} (l : BoolLedger S O A G) (owners : S → O) : BoolLedger S O A G :=
  { l with owner := owners }

theorem review_refines {S O A G : Type} (l : BoolLedger S O A G) (newDuty : S → Bool) :
    (review l newDuty).toLedger = Responsibility.review l.toLedger (fun i => newDuty i = true) := by
  simp only [review, BoolLedger.toLedger, Responsibility.review]
  congr
  funext i
  exact propext (by simp)

theorem transfer_refines {S O A G : Type} (l : BoolLedger S O A G) (owners : S → O) :
    (transfer l owners).toLedger = Responsibility.transfer l.toLedger owners := rfl

def receiptCheck {S O A G R : Type} [DecidableEq O] [DecidableEq A] [DecidableEq G]
    (l : BoolLedger S O A G) (permitted : S → R → Bool)
    (r : Responsibility.Receipt S O A G R) : Bool :=
  l.pending r.source && decide (r.anchor = l.anchor) &&
    decide (r.sourceOrigin = l.origin r.source) &&
    decide (r.owner = l.owner r.source) && permitted r.source r.record

theorem receiptCheck_iff {S O A G R : Type} [DecidableEq O] [DecidableEq A] [DecidableEq G]
    (l : BoolLedger S O A G) (permitted : S → R → Bool)
    (r : Responsibility.Receipt S O A G R) :
    receiptCheck l permitted r = true ↔
      Responsibility.ValidClosure l.toLedger (fun i v => permitted i v = true) r := by
  simp [receiptCheck, Responsibility.ValidClosure, BoolLedger.toLedger, and_assoc]

def close {S O A G R : Type} [DecidableEq S] [DecidableEq O] [DecidableEq A] [DecidableEq G]
    (l : BoolLedger S O A G) (permitted : S → R → Bool)
    (r : Responsibility.Receipt S O A G R) : BoolLedger S O A G :=
  if receiptCheck l permitted r then
    { l with pending := fun i => l.pending i && decide (i ≠ r.source) }
  else l

theorem close_refines {S O A G R : Type} [DecidableEq S] [DecidableEq O] [DecidableEq A] [DecidableEq G]
    (l : BoolLedger S O A G) (permitted : S → R → Bool)
    (r : Responsibility.Receipt S O A G R) (ok : receiptCheck l permitted r = true) :
    (close l permitted r).toLedger =
      Responsibility.closeCertified l.toLedger (fun i v => permitted i v = true) r
        ((receiptCheck_iff l permitted r).mp ok) := by
  simp only [close, ok, if_pos, BoolLedger.toLedger, Responsibility.closeCertified]
  congr
  funext i
  exact propext (by simp)

theorem reject_receipt_unchanged {S O A G R : Type} [DecidableEq S] [DecidableEq O] [DecidableEq A] [DecidableEq G]
    (l : BoolLedger S O A G) (permitted : S → R → Bool)
    (r : Responsibility.Receipt S O A G R) (bad : receiptCheck l permitted r = false) :
    close l permitted r = l := by simp [close, bad]

def finalizedCheck {S O A G : Type} (l : BoolLedger S O A G) (sources : List S)
    (pass auth execution effect : Bool) : Bool :=
  pass && auth && execution && effect && sources.all (fun i => !(l.pending i))

theorem finalizedCheck_iff {S O A G : Type} (l : BoolLedger S O A G) (sources : List S)
    (complete : ∀ i, i ∈ sources) (pass auth execution effect : Bool) :
    finalizedCheck l sources pass auth execution effect = true ↔
      Responsibility.Finalized l.toLedger (pass = true) (auth = true) (execution = true) (effect = true) := by
  simp [finalizedCheck, Responsibility.Finalized, BoolLedger.toLedger, List.all_eq_true, complete, and_assoc]

end IndependentAssetReview


/-! ## OperationalBridge -/
namespace IndependentAssetReview

structure GateRecord where
  kind : String
  scope : String
  subject : String
  actor : String
  fromTick : Nat
  untilTick : Nat
  revoked : Bool

def currentCheck (record : Option GateRecord) (kind scope subject actor : String) (tick : Nat) : Bool :=
  match record with
  | none => false
  | some r => decide (r.kind = kind) && decide (r.scope = scope) &&
      decide (r.subject = subject) && decide (r.actor = actor) &&
      decide (r.fromTick ≤ tick) && decide (tick < r.untilTick) && !r.revoked

def CurrentRecord (record : Option GateRecord) (kind scope subject actor : String) (tick : Nat) : Prop :=
  ∃ r, record = some r ∧ r.kind = kind ∧ r.scope = scope ∧ r.subject = subject ∧ r.actor = actor ∧
    r.fromTick ≤ tick ∧ tick < r.untilTick ∧ r.revoked = false

theorem currentCheck_iff (record : Option GateRecord) (kind scope subject actor : String) (tick : Nat) :
    currentCheck record kind scope subject actor tick = true ↔ CurrentRecord record kind scope subject actor tick := by
  cases record <;> simp [currentCheck, CurrentRecord, and_assoc]

def separateCheck (trusted : List String) (actor issuer : String) : Bool :=
  trusted.contains actor && decide (actor ≠ issuer)

theorem separateCheck_iff (trusted : List String) (actor issuer : String) :
    separateCheck trusted actor issuer = true ↔ actor ∈ trusted ∧ actor ≠ issuer := by
  simp [separateCheck, List.contains_iff_mem]

end IndependentAssetReview


/-! ## HistoryBridge -/
namespace IndependentAssetReview

abbrev AssetKey := String × String × String -- asset ID, byte digest, issue event hash
inductive Event where
  | issued (key : AssetKey)
  | attempt (key : Option AssetKey) (accepted repeated : Bool) (priorCount : Nat)
  | other

def isIssue (key : AssetKey) : Event → Bool
  | .issued k => k == key
  | _ => false

def matchingAccept (key : Option AssetKey) : Event → Bool
  | .attempt k accepted _ _ => (k == key) && accepted
  | _ => false

def priorAcceptCount (prior : List Event) (key : Option AssetKey) : Nat :=
  (prior.filter (matchingAccept key)).length

def eventCheck (prior : List Event) : Event → Bool
  | .issued key => !(prior.any (isIssue key))
  | .other => true
  | .attempt key accepted repeated count =>
    decide (count = priorAcceptCount prior key) &&
    (if accepted then
      (match key with | none => false | some k => prior.any (isIssue k)) &&
      decide (repeated = decide (0 < count))
    else !repeated)

def traceCheckFrom (prior : List Event) : List Event → Bool
  | [] => true
  | e :: es => eventCheck prior e && traceCheckFrom (e :: prior) es

def traceCheck (events : List Event) : Bool := traceCheckFrom [] events

theorem trace_check_at (pre post : List Event) (e : Event) (prior : List Event)
    (h : traceCheckFrom prior (pre ++ e :: post) = true) :
    eventCheck (pre.reverse ++ prior) e = true := by
  induction pre generalizing prior with
  | nil => exact (Bool.and_eq_true _ _).mp h |>.1
  | cons a as ih =>
    have next : traceCheckFrom (a :: prior) (as ++ e :: post) = true :=
      (Bool.and_eq_true _ _).mp h |>.2
    simpa [List.reverse_cons, List.append_assoc] using ih (a :: prior) next

theorem accepted_has_issue (prior : List Event) (key : Option AssetKey) (repeated : Bool) (count : Nat)
    (h : eventCheck prior (.attempt key true repeated count) = true) :
    ∃ k, key = some k ∧ ∃ e ∈ prior, isIssue k e = true := by
  cases key with
  | none => simp [eventCheck] at h
  | some k =>
    have hh : prior.any (isIssue k) = true := by
      simp only [eventCheck, if_true, Bool.and_eq_true, decide_eq_true_eq] at h
      exact h.2.1
    exact ⟨k, rfl, List.any_eq_true.mp hh⟩

theorem repeat_has_previous (prior : List Event) (key : Option AssetKey) (count : Nat)
    (h : eventCheck prior (.attempt key true true count) = true) :
    ∃ e ∈ prior, matchingAccept key e = true := by
  have hh : count = priorAcceptCount prior key := (Bool.and_eq_true _ _).mp h |>.1 |> of_decide_eq_true
  have hp : 0 < count := by
    have h2 := ((Bool.and_eq_true _ _).mp h).2
    have h3 := (Bool.and_eq_true _ _).mp h2 |>.2
    simpa using h3
  have hne : prior.filter (matchingAccept key) ≠ [] := by
    intro he
    simp only [priorAcceptCount, he, List.length_nil] at hh
    omega
  obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil _ hne
  exact ⟨e, (List.mem_filter.mp he).1, (List.mem_filter.mp he).2⟩

theorem trace_accepted_has_prior_issue (pre post : List Event) (key : Option AssetKey) (repeated : Bool) (count : Nat)
    (h : traceCheck (pre ++ .attempt key true repeated count :: post) = true) :
    ∃ k, key = some k ∧ ∃ e ∈ pre, isIssue k e = true := by
  have h1 := trace_check_at pre post (.attempt key true repeated count) [] h
  obtain ⟨k, hk, e, he, hi⟩ := accepted_has_issue _ _ _ _ h1
  exact ⟨k, hk, e, by simpa using he, hi⟩

theorem trace_repeat_has_previous (pre post : List Event) (key : Option AssetKey) (count : Nat)
    (h : traceCheck (pre ++ .attempt key true true count :: post) = true) :
    ∃ e ∈ pre, matchingAccept key e = true := by
  have h1 := trace_check_at pre post (.attempt key true true count) [] h
  obtain ⟨e, he, hm⟩ := repeat_has_previous _ _ _ h1
  exact ⟨e, by simpa using he, hm⟩

end IndependentAssetReview


/-! ## EvidenceBridge -/
namespace IndependentAssetReview
open AssuranceEconomics AssetLifecycle

/-- Each live support restricts a declared base universe. The completeness
and authenticity of that universe/support are external obligations. -/
def supportedWorlds {W : Type} (base : List W) (live : List (W → Bool)) : List W :=
  base.filter (fun w => live.all (fun e => e w))

theorem supportedWorlds_iff {W : Type} (base : List W) (live : List (W → Bool)) (w : W) :
    possible (supportedWorlds base live) w ↔ possible base w ∧ ∀ e ∈ live, e w = true := by
  simp [possible, supportedWorlds, List.mem_filter, List.all_eq_true]

theorem more_support_narrows {W : Type} (base : List W) (old new : List (W → Bool))
    (retained : ∀ e ∈ old, e ∈ new) :
    ∀ w, possible (supportedWorlds base new) w → possible (supportedWorlds base old) w := by
  intro w h
  obtain ⟨hb, hnew⟩ := (supportedWorlds_iff base new w).mp h
  exact (supportedWorlds_iff base old w).mpr ⟨hb, fun e he => hnew e (retained e he)⟩

/-- A lost concrete witness invalidates the old HOLD asset even if a new pair
can re-establish HOLD. This is about the original asset, not label equality. -/
theorem hold_lost_positive {W : Type} [BEq W] [LawfulBEq W]
    (xs : List W) (p n : W) (lost : p ∉ xs) :
    applicableCheck xs (.hold p n) = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  exact lost ((applicableCheck_iff xs (.hold p n)).mp h).1

/-- A rejected boundary can add a duty independently of the ability to
construct a qualified Stage. Later qualification and transfer do not close it. -/
theorem rejected_review_survives_recovery {W V S O A G : Type}
    (l : Responsibility.Ledger S O A G) (required : S → Prop)
    (stages : List (Stage W V S O)) (i : S) (hi : required i)
    (pass auth executed effect : Prop) :
    (afterStages (Responsibility.review l required) stages).pending i ∧
    ¬ Responsibility.Finalized (afterStages (Responsibility.review l required) stages)
      pass auth executed effect := by
  have hp : (Responsibility.review l required).pending i := Or.inr hi
  exact ⟨(trace_preserves_duty_anchor_origin (Responsibility.review l required) stages i).2.2 hp,
    trace_pending_blocks_finalization (Responsibility.review l required) stages i hp pass auth executed effect⟩

-- Synthetic evidence withdrawal followed by recovery.
def base : List (Nat × Nat) := [(2,2),(4,4)]
def low (w : Nat × Nat) : Bool := decide (w.1 + w.2 ≤ 6)
def oldPass : FiniteAsset (Nat × Nat) := .pass [(2,2)]
example : intrinsicCheck low oldPass = true := by decide
example : applicableCheck (supportedWorlds base [low]) oldPass = true := by decide
example : applicableCheck (supportedWorlds base []) oldPass = false := by decide
example : direct (supportedWorlds base []) low = .hold := by decide
example : applicableCheck (supportedWorlds base [low]) oldPass = true := by decide

end IndependentAssetReview


/-! ## RuntimeCore -/
namespace LifecycleRuntime
open Lean AssuranceEconomics AssetLifecycle IndependentAssetReview

abbrev World := Nat × Nat
inductive Criterion where
  | total | first | second
  deriving DecidableEq, Repr, FromJson, ToJson
inductive Projection where
  | identity | sum
  deriving DecidableEq, Repr, FromJson, ToJson
inductive Kind where
  | pass | fail | hold | inconsistent
  deriving DecidableEq, Repr, FromJson, ToJson

def predicate (c : Criterion) (w : World) : Bool :=
  match c with
  | .total => decide (w.1 + w.2 ≤ 6)
  | .first => decide (w.1 ≤ 3)
  | .second => decide (w.2 ≤ 3)

def project (p : Projection) (w : World) : World :=
  match p with
  | .identity => w
  | .sum => (w.1 + w.2, 0)

structure AssetDoc where
  id : String
  version : Nat
  issuer : String
  scope : String
  criterion : Criterion
  kind : Kind
  envelope : List World
  witnesses : Option (World × World)
  deriving DecidableEq, Repr, FromJson, ToJson

def AssetDoc.asset (d : AssetDoc) : Option (FiniteAsset World) :=
  match d.kind, d.witnesses with
  | .pass, none => some (.pass d.envelope)
  | .fail, none => some (.fail d.envelope)
  | .inconsistent, none => some (.inconsistent d.envelope)
  | .hold, some (a,b) => if d.envelope.isEmpty then some (.hold a b) else none
  | _, _ => none

structure Evidence where
  id : String
  fromTick : Nat
  untilTick : Nat
  allowed : List World
  deriving DecidableEq, Repr, FromJson, ToJson

structure Grant where
  action : String
  actor : String
  subject : String
  scope : String
  fromTick : Nat
  untilTick : Nat
  deriving DecidableEq, Repr, FromJson, ToJson

structure Permit where
  source : Nat
  owner : String
  anchor : String
  origin : Nat
  assetRaw : String
  epoch : Nat
  token : String
  fromTick : Nat
  untilTick : Nat
  deriving DecidableEq, Repr, FromJson, ToJson

structure Policy where
  scope : String
  issuer : String
  reviewers : List String
  owners : List String
  initialOwner : String
  criterion : Criterion
  menu : List Criterion
  projection : Projection
  base : List World
  supports : List Evidence
  pins : List String
  grants : List Grant
  receipts : List Permit
  deriving Repr, FromJson, ToJson

def decodeAsset (raw : String) : Except String AssetDoc := Json.parse raw >>= fromJson?

def bindingCheck (p : Policy) (raw : String) (d : AssetDoc) : Bool :=
  p.pins.contains raw && decide (d.scope = p.scope) && decide (d.issuer = p.issuer) &&
  decide (d.criterion = p.criterion)

structure Certified (p : Policy) where
  raw : String
  doc : AssetDoc
  a : FiniteAsset World
  decoded : decodeAsset raw = .ok doc
  shape : doc.asset = some a
  bound : bindingCheck p raw doc = true
  intrinsic : intrinsicCheck (predicate p.criterion) a = true

def certify (p : Policy) (raw : String) : Option (Certified p) :=
  match h : decodeAsset raw with
  | .error _ => none
  | .ok d =>
    match hd : d.asset with
    | none => none
    | some a =>
      if hb : bindingCheck p raw d = true then
        if hi : intrinsicCheck (predicate p.criterion) a = true then
          some ⟨raw,d,a,h,hd,hb,hi⟩
        else none
      else none

theorem certify_accept_iff (p : Policy) (raw : String) :
    (certify p raw).isSome = true ↔
    ∃ d a, decodeAsset raw = .ok d ∧ d.asset = some a ∧
      bindingCheck p raw d = true ∧ Intrinsic (goal (predicate p.criterion)) a.toAsset := by
  unfold certify
  split <;> rename_i d hd
  · simp [hd]
  · split <;> rename_i ha
    · simp [hd,ha]
    · rename_i a
      split <;> rename_i hb
      · split <;> rename_i hi
        · simp [hd,ha,hb,(intrinsicCheck_iff _ _).mp hi]
        · have hn : ¬ Intrinsic (goal (predicate p.criterion)) a.toAsset :=
            fun h => hi ((intrinsicCheck_iff _ _).mpr h)
          simp [hd,ha,hb,hn]
      · simp [hd,ha,hb]

theorem certificate_intrinsic (p : Policy) (c : Certified p) :
    Intrinsic (goal (predicate p.criterion)) c.a.toAsset :=
  (intrinsicCheck_iff _ _).mp c.intrinsic

def cacheLookup (raw : String) {p : Policy} : List (Certified p) → Option (Certified p)
  | [] => none
  | c :: cs => if c.raw = raw then some c else cacheLookup raw cs

theorem cacheLookup_exact {p : Policy} (raw : String) (cs : List (Certified p))
    (c : Certified p) (h : cacheLookup raw cs = some c) : c.raw = raw ∧ c ∈ cs := by
  induction cs with
  | nil => simp [cacheLookup] at h
  | cons a as ih =>
    by_cases ha : a.raw = raw
    · simp [cacheLookup, ha] at h
      subst c
      exact ⟨ha, List.mem_cons_self⟩
    · have hh := ih (by simpa [cacheLookup,ha] using h)
      exact ⟨hh.1, List.mem_cons_of_mem _ hh.2⟩

def live (p : Policy) (tick : Nat) (revoked : List String) : List Evidence :=
  p.supports.filter fun e =>
    decide (e.fromTick ≤ tick ∧ tick < e.untilTick) && !revoked.contains e.id

def worlds (p : Policy) (tick : Nat) (revoked : List String) : List World :=
  supportedWorlds p.base ((live p tick revoked).map fun e => fun w => e.allowed.contains w)

theorem world_exact (p : Policy) (tick : Nat) (revoked : List String) (w : World) :
    w ∈ worlds p tick revoked ↔ w ∈ p.base ∧ ∀ e ∈ live p tick revoked, w ∈ e.allowed := by
  change possible (supportedWorlds p.base ((live p tick revoked).map fun e => fun w => e.allowed.contains w)) w ↔ _
  rw [supportedWorlds_iff]
  simp only [possible, List.mem_map]
  constructor
  · rintro ⟨hb, h⟩
    exact ⟨hb, fun e he => List.contains_iff_mem.mp (h _ ⟨e,he,rfl⟩)⟩
  · rintro ⟨hb,h⟩
    refine ⟨hb, ?_⟩
    rintro _ ⟨e,he,rfl⟩
    exact List.contains_iff_mem.mpr (h e he)

def grant (p : Policy) (tick : Nat) (action actor subject : String) : Bool :=
  p.grants.any fun g =>
    decide (g.action = action ∧ g.actor = actor ∧ g.subject = subject ∧ g.scope = p.scope ∧
      g.fromTick ≤ tick ∧ tick < g.untilTick)

def role (p : Policy) (actor : String) : Bool := separateCheck p.reviewers actor p.issuer

-- Image coverage is guaranteed by construction (the target is xs.map f).
-- In the identity case, candidate agreement is also by construction.
def menuOK (p : Policy) (xs : List World) : Bool :=
  p.menu.contains p.criterion &&
    match p.projection with
    | .identity => true
    | .sum => p.menu.all fun k => agreesCheck xs (project p.projection) (predicate k) (predicate k)

theorem subset_self {W : Type} [BEq W] [LawfulBEq W] (xs : List W) :
    subset xs xs = true := (subset_iff xs xs).mpr (fun _ h => h)

theorem menuOK_equivalent (p : Policy) (xs : List World) :
    menuOK p xs =
      (p.menu.contains p.criterion &&
        menuCheck xs (xs.map (project p.projection)) (project p.projection)
          p.menu predicate predicate) := by
  unfold menuOK menuCheck forwardCheck coverCheck
  rw [subset_self]
  cases h : p.projection <;> simp [h,agreesCheck,project]

/-- A transport valid on the whole declared base remains valid after
evidence selects any subset, provided the target is rebuilt as its exact image.
This is not a claim about new worlds, new goals or a changed target semantics. -/
theorem base_port_restricts {W V : Type} (base xs : List W) (f : W → V)
    (g : W → Bool) (h : V → Bool)
    (sub : ∀ w ∈ xs, w ∈ base)
    (hp : ExactPort (possible base) (goal g) (possible (base.map f)) (goal h) f) :
    ExactPort (possible xs) (goal g) (possible (xs.map f)) (goal h) f :=
  ⟨fun w hw => List.mem_map.mpr ⟨w,hw,rfl⟩,
   fun _ hv => List.mem_map.mp hv,
   fun w hw => hp.agrees w (sub w hw)⟩

theorem base_menu_stable (p : Policy) (xs : List World)
    (sub : ∀ w ∈ xs, w ∈ p.base) (ok : menuOK p p.base = true) :
    menuOK p xs = true := by
  rw [menuOK_equivalent] at ok ⊢
  simp only [Bool.and_eq_true,List.contains_iff_mem] at ok ⊢
  have ne : p.menu ≠ [] := by intro eq; have h := ok.1; simp [eq] at h
  have ports := (menuCheck_iff p.base (p.base.map (project p.projection)) (project p.projection)
    p.menu predicate predicate ne).mp ok.2
  exact ⟨ok.1,(menuCheck_iff xs (xs.map (project p.projection)) (project p.projection)
     p.menu predicate predicate ne).mpr (fun k hk =>
     base_port_restricts _ _ _ _ _ sub (ports k hk))⟩

def reusable (p : Policy) (xs : List World) (tick : Nat) (actor : String) (c : Certified p) : Bool :=
  role p actor && grant p tick "review" actor c.raw &&
    applicableCheck xs c.a && menuOK p xs

theorem reusable_iff {p : Policy} (xs : List World) (tick : Nat) (actor : String)
    (c : Certified p) :
    reusable p xs tick actor c = true ↔
    role p actor = true ∧ grant p tick "review" actor c.raw = true ∧
      Applicable (possible xs) c.a.toAsset ∧ p.criterion ∈ p.menu ∧
      ∀ k ∈ p.menu, ExactPort (possible xs) (goal (predicate k))
        (possible (xs.map (project p.projection))) (goal (predicate k)) (project p.projection) := by
  by_cases mem : p.criterion ∈ p.menu
  · have ne : p.menu ≠ [] := by intro eq; simp [eq] at mem
    simp [reusable,menuOK_equivalent,applicableCheck_iff,List.contains_iff_mem,mem,
      menuCheck_iff xs (xs.map (project p.projection)) (project p.projection) p.menu predicate predicate ne,and_assoc]
  · simp [reusable,menuOK_equivalent,List.contains_iff_mem,mem]

theorem reusable_exact {p : Policy} (xs : List World) (tick : Nat) (actor : String)
    (c : Certified p) (h : reusable p xs tick actor c = true) :
    (∀ k ∈ p.menu, ExactPort (possible xs) (goal (predicate k))
       (possible (xs.map (project p.projection))) (goal (predicate k)) (project p.projection)) ∧
    Meaning (possible (xs.map (project p.projection))) (goal (predicate p.criterion)) c.a.toAsset.verdict ∧
    c.a.toAsset.verdict = direct (xs.map (project p.projection)) (predicate p.criterion) := by
  simp only [reusable, menuOK_equivalent, Bool.and_eq_true, List.contains_iff_mem] at h
  have mem := h.2.1
  have ne : p.menu ≠ [] := by
    intro eq; simp [eq] at mem
  have ports := (menuCheck_iff xs (xs.map (project p.projection)) (project p.projection)
    p.menu predicate predicate ne).mp h.2.2
  have m := transport_current_asset (ports _ mem) c.a.toAsset
      (certificate_intrinsic p c) ((applicableCheck_iff _ _).mp h.1.2)
  have hp := (portCheck_iff xs (xs.map (project p.projection)) (project p.projection)
    (predicate p.criterion) (predicate p.criterion)).mpr (ports _ mem)
  exact ⟨ports,m,stage_direct_equal xs (xs.map (project p.projection)) (project p.projection)
    (predicate p.criterion) (predicate p.criterion) c.a c.intrinsic h.1.2 hp true true⟩

theorem runtime_transports_menu {p : Policy} (xs : List World) (tick : Nat) (actor : String)
    (c : Certified p) (ok : reusable p xs tick actor c = true) :
    ∀ k ∈ p.menu, ∀ r, Meaning (possible xs) (goal (predicate k)) r ↔
      Meaning (possible (xs.map (project p.projection))) (goal (predicate k)) r := by
  simp only [reusable,menuOK_equivalent,Bool.and_eq_true,List.contains_iff_mem] at ok
  have ne : p.menu ≠ [] := by
    intro eq; have h := ok.2.1; simp [eq] at h
  exact menu_transports xs (xs.map (project p.projection)) (project p.projection)
    p.menu predicate predicate ne ok.2.2

def isPass : Verdict → Bool
  | .pass => true
  | _ => false

theorem isPass_iff (v : Verdict) : isPass v = true ↔ v = .pass := by cases v <;> simp [isPass]

def eligible (p : Policy) (tick : Nat) (revoked : List String) (actor : String)
    (c : Certified p) : Bool :=
  reusable p (worlds p tick revoked) tick actor c &&
    !(live p tick revoked).isEmpty && isPass c.a.toAsset.verdict

theorem eligible_sound {p : Policy} (tick : Nat) (revoked : List String) (actor : String)
    (c : Certified p) (h : eligible p tick revoked actor c = true) :
    Meaning (possible ((worlds p tick revoked).map (project p.projection)))
      (goal (predicate p.criterion)) .pass ∧
    role p actor = true ∧ grant p tick "review" actor c.raw = true ∧
    (live p tick revoked).isEmpty = false := by
  simp only [eligible, Bool.and_eq_true, Bool.not_eq_true, isPass_iff] at h
  have hm := (reusable_exact _ _ _ c h.1.1).2.1
  rw [h.2] at hm
  have hg := h.1.1
  simp only [reusable, Bool.and_eq_true] at hg
  exact ⟨hm,hg.1.1.1,hg.1.1.2,by simpa using h.1.2⟩

-- Expiry alone can only expand the feasible set if no new support enters.
theorem live_loss_expands (p : Policy) (t u : Nat) (a b : List String)
    (loss : ∀ e ∈ live p u b, e ∈ live p t a) :
    ∀ w, w ∈ worlds p t a → w ∈ worlds p u b := by
  intro w hw
  obtain ⟨hb,h⟩ := (world_exact p t a w).mp hw
  exact (world_exact p u b w).mpr ⟨hb, fun e he => h e (loss e he)⟩

end LifecycleRuntime


/-! ## StateMachine -/
namespace LifecycleRuntime
open Lean AssuranceEconomics AssetLifecycle IndependentAssetReview

structure Duties where
  ledger : BoolLedger Nat String String Nat
  next : Nat
  bounded : ∀ i, ledger.pending i = true → i < next

def Duties.empty (anchor owner : String) : Duties :=
  ⟨⟨anchor,fun _ => 0,fun _ => owner,fun _ => false⟩,0, by simp⟩

def Duties.registerOrigin (d : Duties) (origin : Nat) : BoolLedger Nat String String Nat :=
  { d.ledger with origin := fun i => if i = d.next then origin else d.ledger.origin i }

def Duties.enroll (d : Duties) (owner : String) (origin : Nat) : Duties :=
  ⟨transfer (IndependentAssetReview.review (d.registerOrigin origin) (fun i => decide (i = d.next)))
      (fun i => if i = d.next then owner else d.ledger.owner i),
    d.next+1, by
      intro i h
      simp only [transfer, IndependentAssetReview.review, Duties.registerOrigin, Bool.or_eq_true, decide_eq_true_eq] at h
      rcases h with h|h
      · have := d.bounded i h; omega
      · omega⟩

def Duties.assign (d : Duties) (i : Nat) (to : String) : Duties :=
  { d with ledger := transfer d.ledger (fun j => if j=i then to else d.ledger.owner j) }

def Duties.discharge (d : Duties) (permitted : Nat → Permit → Bool)
    (r : Responsibility.Receipt Nat String String Nat Permit) : Duties :=
  { d with ledger := IndependentAssetReview.close d.ledger permitted r
           bounded := by
             intro i h
             by_cases ok : receiptCheck d.ledger permitted r = true
             · simp [IndependentAssetReview.close,ok] at h
               exact d.bounded i h.1
             · exact d.bounded i (by simpa [IndependentAssetReview.close,ok] using h) }

def Duties.clear (d : Duties) : Bool :=
  (List.range d.next).all fun i => !(d.ledger.pending i)

theorem duties_clear_exact (d : Duties) : d.clear = true ↔ ∀ i, ¬ d.ledger.toLedger.pending i := by
  simp only [Duties.clear, List.all_eq_true, List.mem_range, Bool.not_eq_true', BoolLedger.toLedger]
  constructor
  · intro h i hp
    have hh := h i (d.bounded i hp)
    simp [hp] at hh
  · intro h i _
    exact Bool.eq_false_iff.mpr (h i)

theorem enrollment_fresh (d : Duties) : d.ledger.pending d.next = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  exact Nat.lt_irrefl _ (d.bounded _ h)

theorem enrollment_new_and_old (d : Duties) (owner : String) (origin : Nat) :
    (d.enroll owner origin).ledger.pending d.next = true ∧
    ∀ i, d.ledger.pending i = true → (d.enroll owner origin).ledger.pending i = true := by
  simp [Duties.enroll,transfer,IndependentAssetReview.review,Duties.registerOrigin]
  intro i h; exact Or.inl h

theorem enrollment_refines (d : Duties) (owner : String) (origin : Nat) :
    (d.enroll owner origin).ledger.toLedger =
      Responsibility.transfer (Responsibility.review (d.registerOrigin origin).toLedger (fun i => i=d.next))
        (fun i => if i=d.next then owner else d.ledger.owner i) := by
  simp [Duties.enroll, transfer_refines, review_refines]

theorem enrollment_origin (d : Duties) (owner : String) (origin : Nat) :
    (d.enroll owner origin).ledger.origin d.next = origin ∧
    (∀ i, i < d.next → (d.enroll owner origin).ledger.origin i = d.ledger.origin i) := by
  simp [Duties.enroll,transfer,IndependentAssetReview.review,Duties.registerOrigin]
  intro i hi
  have hn : i ≠ d.next := by omega
  simp [hn]

theorem assign_refines (d : Duties) (i : Nat) (to : String) :
    (d.assign i to).ledger.toLedger =
      Responsibility.transfer d.ledger.toLedger (fun j => if j=i then to else d.ledger.owner j) := rfl

theorem discharge_refines (d : Duties) (permitted : Nat → Permit → Bool)
    (r : Responsibility.Receipt Nat String String Nat Permit)
    (ok : receiptCheck d.ledger permitted r = true) :
    (d.discharge permitted r).ledger.toLedger =
      Responsibility.closeCertified d.ledger.toLedger (fun i v => permitted i v = true) r
        ((receiptCheck_iff _ _ _).mp ok) := close_refines _ _ _ ok

structure State (p : Policy) where
  tick : Nat
  revoked : List String
  epoch : Nat
  reviewer : String
  asset : Option (Certified p)
  cache : List (Certified p)
  duties : Duties
  executed : Option Nat
  effected : Option Nat

def initial (p : Policy) : State p :=
  ⟨0,[],0,"",none,[],Duties.empty p.scope p.initialOwner,none,none⟩

def State.current {p : Policy} (s : State p) : Bool :=
  match s.asset with
  | none => false
  | some c => reusable p (worlds p s.tick s.revoked) s.tick s.reviewer c

def State.pass {p : Policy} (s : State p) : Bool :=
  match s.asset with
  | none => false
  | some c => eligible p s.tick s.revoked s.reviewer c

def State.assetRaw {p : Policy} (s : State p) : String :=
  (s.asset.map (·.raw)).getD ""

def State.reviewed {p : Policy} (s : State p) : State p :=
  { s with epoch := s.epoch+1, executed := none, effected := none,
           duties := if s.pass then s.duties else s.duties.enroll p.initialOwner (s.epoch+1) }

theorem review_enrolls {p : Policy} (s : State p) (bad : s.pass = false) :
    s.reviewed.duties.ledger.pending s.duties.next = true := by
  simp [State.reviewed,bad,(enrollment_new_and_old s.duties p.initialOwner (s.epoch+1)).1]

theorem review_no_implicit_close {p : Policy} (s : State p) (i : Nat)
    (h : s.duties.ledger.pending i = true) :
    s.reviewed.duties.ledger.pending i = true := by
  unfold State.reviewed
  split
  · exact h
  · exact (enrollment_new_and_old _ _ _).2 i h

theorem review_resets_execution {p : Policy} (s : State p) :
    s.reviewed.executed = none ∧ s.reviewed.effected = none := ⟨rfl,rfl⟩

def permitOK {p : Policy} (s : State p) (i : Nat) (r : Permit) : Bool :=
  decide (r ∈ p.receipts ∧ r.source = i ∧ r.epoch = s.epoch ∧ r.assetRaw = s.assetRaw ∧
    r.fromTick ≤ s.tick ∧ s.tick < r.untilTick) &&
  s.pass && grant p s.tick "close" r.owner r.token

def Permit.receipt (r : Permit) : Responsibility.Receipt Nat String String Nat Permit :=
  ⟨r.source,r.anchor,r.origin,r.owner,r⟩

def closeOK {p : Policy} (s : State p) (actor : String) (r : Permit) : Bool :=
  decide (actor = r.owner) && receiptCheck s.duties.ledger (permitOK s) r.receipt

def finalOK {p : Policy} (s : State p) (actor : String) : Bool :=
  s.pass && grant p s.tick "finalize" actor s.assetRaw &&
    decide (s.executed = some s.epoch) && decide (s.effected = some s.epoch) && s.duties.clear

theorem final_exact {p : Policy} (s : State p) (actor : String) :
    finalOK s actor = true ↔
      Responsibility.Finalized s.duties.ledger.toLedger
        (s.pass = true) (grant p s.tick "finalize" actor s.assetRaw = true)
        (s.executed = some s.epoch) (s.effected = some s.epoch) := by
  simp [finalOK,Responsibility.Finalized,duties_clear_exact,and_assoc]

theorem final_numeric_sound {p : Policy} (s : State p) (actor : String)
    (ok : finalOK s actor = true) :
    Meaning (possible ((worlds p s.tick s.revoked).map (project p.projection)))
      (goal (predicate p.criterion)) .pass := by
  have h := ((final_exact s actor).mp ok).1
  cases ha : s.asset with
  | none => simp [State.pass,ha] at h
  | some c =>
    have he : eligible p s.tick s.revoked s.reviewer c = true := by simpa [State.pass,ha] using h
    exact (eligible_sound _ _ _ c he).1

inductive Action where
  | review (raw actor : String)
  | advance (tick : Nat)
  | revoke (id actor : String)
  | assign (source : Nat) (actor recipient : String)
  | discharge (actor : String) (permit : Permit)
  | execute (actor : String)
  | effect (actor : String)
  | finalize (actor : String)
  deriving Repr

structure Result (p : Policy) where
  state : State p
  accepted : Bool
  reason : String
  cacheHit : Bool := false
  certifiedNow : Bool := false

def reject {p : Policy} (s : State p) (why : String) : Result p := ⟨s,false,why,false,false⟩

def proposedReview {p : Policy} (s : State p) (raw actor : String) : State p :=
  let hit := cacheLookup raw s.cache
  let found := match hit with | some c => some c | none => certify p raw
  let cache := match hit, found with | none, some c => c :: s.cache | _, _ => s.cache
  { s with reviewer := actor, asset := found, cache := cache }

def assess {p : Policy} (s : State p) (raw actor : String) : Result p :=
  let hit := cacheLookup raw s.cache
  let found := match hit with | some c => some c | none => certify p raw
  let next := (proposedReview s raw actor).reviewed
  ⟨next,next.current,if next.current then "qualified" else "review_failed",hit.isSome,hit.isNone && found.isSome⟩

def step {p : Policy} (s : State p) : Action → Result p
  | .review raw actor => assess s raw actor
  | .advance tick =>
    if s.tick < tick then ⟨({s with tick := tick} : State p).reviewed,true,"time_advanced",false,false⟩
    else reject s "clock_not_increasing"
  | .revoke id actor =>
    if (p.supports.any fun e => e.id == id) && !s.revoked.contains id &&
        grant p s.tick "revoke" actor id then
      ⟨({s with revoked := id :: s.revoked} : State p).reviewed,true,"revoked",false,false⟩
    else reject s "revocation_denied"
  | .assign i actor recipient =>
    if s.duties.ledger.pending i && decide (s.duties.ledger.owner i = actor) &&
      p.owners.contains recipient && grant p s.tick "assign" actor (toString i ++ ":" ++ recipient) then
      ⟨{s with duties := s.duties.assign i recipient},true,"assigned",false,false⟩
    else reject s "assignment_denied"
  | .discharge actor r =>
    if closeOK s actor r then
      ⟨{s with duties := s.duties.discharge (permitOK s) r.receipt},true,"discharged",false,false⟩
    else reject s "closure_denied"
  | .execute actor =>
    if s.pass && s.duties.clear && grant p s.tick "execute" actor s.assetRaw &&
        s.executed.isNone then
      ⟨{s with executed := some s.epoch},true,"executed",false,false⟩
    else reject s "execution_denied"
  | .effect actor =>
    if s.pass && s.duties.clear && grant p s.tick "effect" actor s.assetRaw &&
      decide (s.executed = some s.epoch) && s.effected.isNone then
      ⟨{s with effected := some s.epoch},true,"effect_confirmed",false,false⟩
    else reject s "effect_denied"
  | .finalize actor =>
    if finalOK s actor then ⟨s,true,"finalized",false,false⟩
    else reject s "finalization_denied"

-- For every actual transition, removal of a pending duty requires the exact
-- closure action and a valid upstream source-bound receipt (not a PASS).
theorem step_removal_requires_closure {p : Policy} (s : State p) (a : Action) (i : Nat)
    (before : s.duties.ledger.pending i = true)
    (after : (step s a).state.duties.ledger.pending i = false) :
    ∃ actor r, a = .discharge actor r ∧ i = r.source ∧
      Responsibility.ValidClosure s.duties.ledger.toLedger (fun j v => permitOK s j v = true) r.receipt := by
  cases a with
  | review raw actor =>
    have h := review_no_implicit_close (proposedReview s raw actor) i
      (by simpa [proposedReview] using before)
    simp [step,assess,h] at after
  | advance tick =>
    simp only [step] at after
    split at after
    · have h := review_no_implicit_close ({s with tick := tick} : State p) i before
      simp [h] at after
    · simp [reject,before] at after
  | revoke id actor =>
    simp only [step] at after
    split at after
    · have h := review_no_implicit_close ({s with revoked := id :: s.revoked} : State p) i before
      simp [h] at after
    · simp [reject,before] at after
  | assign j actor recipient =>
    simp only [step] at after
    split at after <;> simp [reject,Duties.assign,transfer,before] at after
  | discharge actor r =>
    simp only [step] at after
    split at after <;> rename_i ok
    · have hc : receiptCheck s.duties.ledger (permitOK s) r.receipt = true :=
        (Bool.and_eq_true _ _).mp ok |>.2
      have hv := (receiptCheck_iff _ _ _).mp hc
      have ha : ¬ (Responsibility.closeCertified s.duties.ledger.toLedger
         (fun j v => permitOK s j v = true) r.receipt hv).pending i := by
        rw [← discharge_refines _ _ _ hc]
        change ¬ (s.duties.discharge (permitOK s) r.receipt).ledger.pending i = true
        change (s.duties.discharge (permitOK s) r.receipt).ledger.pending i = false at after
        simp [after]
      exact ⟨actor,r,rfl,(Responsibility.removal_requires_valid_record _ _ _ hv i before ha).1,hv⟩
    · simp [reject,before] at after
  | execute actor => simp only [step] at after; split at after <;> simp [reject,before] at after
  | effect actor => simp only [step] at after; split at after <;> simp [reject,before] at after
  | finalize actor => simp only [step] at after; split at after <;> simp [reject,before] at after

theorem successful_finalization {p : Policy} (s : State p) (actor : String)
    (ok : (step s (.finalize actor)).accepted = true) :
    Meaning (possible ((worlds p s.tick s.revoked).map (project p.projection)))
      (goal (predicate p.criterion)) .pass ∧
    Responsibility.Finalized s.duties.ledger.toLedger
      (s.pass = true) (grant p s.tick "finalize" actor s.assetRaw = true)
      (s.executed = some s.epoch) (s.effected = some s.epoch) := by
  simp only [step] at ok
  split at ok <;> rename_i h
  · exact ⟨final_numeric_sound _ _ h,(final_exact _ _).mp h⟩
  · simp [reject] at ok

end LifecycleRuntime


/-! ## Proofs -/
namespace LifecycleRuntime
open AssuranceEconomics AssetLifecycle IndependentAssetReview

theorem certify_exact {p : Policy} {raw : String} {c : Certified p}
    (h : certify p raw = some c) : c.raw = raw := by
  unfold certify at h
  split at h
  · contradiction
  · split at h
    · contradiction
    · split at h
      · split at h
        · cases h; rfl
        · contradiction
      · contradiction

theorem proposed_asset_exact {p : Policy} (s : State p) (raw actor : String)
    (c : Certified p) (h : (proposedReview s raw actor).asset = some c) : c.raw = raw := by
  simp only [proposedReview] at h
  cases hit : cacheLookup raw s.cache with
  | none => exact certify_exact (by simpa [hit] using h)
  | some a =>
    have ha : a = c := by simpa [hit] using h
    subst c
    exact (cacheLookup_exact _ _ _ hit).1

theorem actual_review_sound {p : Policy} (s : State p) (raw actor : String)
    (ok : (step s (.review raw actor)).accepted = true) :
    ∃ c : Certified p, (step s (.review raw actor)).state.asset = some c ∧ c.raw = raw ∧
      Meaning (possible ((worlds p s.tick s.revoked).map (project p.projection)))
        (goal (predicate p.criterion)) c.a.toAsset.verdict ∧
      c.a.toAsset.verdict = direct ((worlds p s.tick s.revoked).map (project p.projection))
        (predicate p.criterion) := by
  have h : (proposedReview s raw actor).reviewed.current = true := by simpa [step,assess] using ok
  cases ha : (proposedReview s raw actor).asset with
  | none => simp [State.current,State.reviewed,ha] at h
  | some c =>
    have hr : reusable p (worlds p s.tick s.revoked) s.tick actor c = true := by
      simp only [State.current,State.reviewed,ha] at h
      simpa [proposedReview] using h
    have hm := (reusable_exact _ _ _ c hr).2
    exact ⟨c,by simpa [step,assess,State.reviewed] using ha,proposed_asset_exact _ _ _ c ha,hm⟩

theorem actual_review_creates_duty {p : Policy} (s : State p) (raw actor : String)
    (bad : (step s (.review raw actor)).state.pass = false) :
    (step s (.review raw actor)).state.duties.ledger.pending s.duties.next = true := by
  have hb : (proposedReview s raw actor).pass = false := by
    simpa [step,assess,State.reviewed,State.pass] using bad
  have h := review_enrolls (proposedReview s raw actor) hb
  simpa [step,assess,proposedReview] using h

theorem actual_advance_reassesses {p : Policy} (s : State p) (tick : Nat)
    (ht : s.tick < tick) (bad : ({s with tick := tick} : State p).pass = false) :
    (step s (.advance tick)).state.duties.ledger.pending s.duties.next = true ∧
    (step s (.advance tick)).state.executed = none ∧
    (step s (.advance tick)).state.effected = none := by
  have h := review_enrolls ({s with tick := tick} : State p) bad
  simp [step,ht,h,State.reviewed] at *
  exact h

theorem review_new_origin {p : Policy} (s : State p) (bad : s.pass = false) :
    s.reviewed.duties.ledger.origin s.duties.next = s.epoch+1 := by
  simp [State.reviewed,bad,(enrollment_origin s.duties p.initialOwner (s.epoch+1)).1]

theorem actual_close_exact {p : Policy} (s : State p) (actor : String) (r : Permit)
    (ok : (step s (.discharge actor r)).accepted = true) :
    ¬ (step s (.discharge actor r)).state.duties.ledger.toLedger.pending r.source ∧
    ∀ i, i ≠ r.source →
      ((step s (.discharge actor r)).state.duties.ledger.toLedger.pending i ↔
       s.duties.ledger.toLedger.pending i) := by
  have h : closeOK s actor r = true := by
    simp only [step] at ok
    split at ok <;> rename_i h
    · exact h
    · simp [reject] at ok
  have hc := (Bool.and_eq_true _ _).mp h |>.2
  simp only [step,h,if_true]
  rw [discharge_refines _ _ _ hc]
  exact Responsibility.closure_removes_exact_source _ _ _ ((receiptCheck_iff _ _ _).mp hc)

theorem wrong_actor_cannot_close {p : Policy} (s : State p) (actor : String) (r : Permit)
    (bad : actor ≠ r.owner) : (step s (.discharge actor r)).state = s := by
  simp [step,closeOK,bad,reject]

theorem actual_execute_requires_gates {p : Policy} (s : State p) (actor : String)
    (ok : (step s (.execute actor)).accepted = true) :
    s.pass = true ∧ s.duties.clear = true ∧ grant p s.tick "execute" actor s.assetRaw = true ∧
    (step s (.execute actor)).state.executed = some s.epoch := by
  simp only [step] at ok ⊢
  split at ok <;> rename_i h
  · simp only [Bool.and_eq_true] at h
    exact ⟨h.1.1.1,h.1.1.2,h.1.2,by simp [h.1.1.1,h.1.1.2,h.1.2,h.2]⟩
  · simp [reject] at ok

theorem actual_effect_requires_execution {p : Policy} (s : State p) (actor : String)
    (ok : (step s (.effect actor)).accepted = true) :
    s.executed = some s.epoch ∧ grant p s.tick "effect" actor s.assetRaw = true ∧
    (step s (.effect actor)).state.effected = some s.epoch := by
  simp only [step] at ok ⊢
  split at ok <;> rename_i h
  · simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    exact ⟨h.1.2,h.1.1.2,by simp [h.1.1.1.1,h.1.1.1.2,h.1.1.2,h.1.2,h.2]⟩
  · simp [reject] at ok

theorem permit_is_current_and_bound {p : Policy} (s : State p) (i : Nat) (r : Permit)
    (ok : permitOK s i r = true) :
    r ∈ p.receipts ∧ r.source = i ∧ r.epoch = s.epoch ∧ r.assetRaw = s.assetRaw ∧
    r.fromTick ≤ s.tick ∧ s.tick < r.untilTick ∧ s.pass = true ∧
    grant p s.tick "close" r.owner r.token = true := by
  simpa [permitOK,and_assoc] using ok

-- An accepted effect record cannot first appear in a state except through
-- the effect transition, which independently checks authorization + execution.
theorem newly_recorded_effect {p : Policy} (s : State p) (a : Action) (e : Nat)
    (before : s.effected ≠ some e) (after : (step s a).state.effected = some e) :
    ∃ actor, a = .effect actor ∧ (step s a).accepted = true ∧
      s.executed = some s.epoch ∧ e = s.epoch := by
  cases a with
  | review raw actor => simp [step,assess,State.reviewed] at after
  | advance t => simp only [step] at after; split at after <;> simp [State.reviewed,reject,before] at after
  | revoke id actor => simp only [step] at after; split at after <;> simp [State.reviewed,reject,before] at after
  | assign i a b => simp only [step] at after; split at after <;> simp [reject,before] at after
  | discharge a r => simp only [step] at after; split at after <;> simp [reject,before] at after
  | execute a => simp only [step] at after; split at after <;> simp [reject,before] at after
  | effect actor =>
    simp only [step] at after
    split at after <;> rename_i h
    · have ha : s.epoch = e := Option.some.inj after
      have h' : (step s (.effect actor)).accepted = true := by simp [step,h]
      exact ⟨actor,rfl,h',(actual_effect_requires_execution s actor h').1,ha.symm⟩
    · simp [reject,before] at after
  | finalize actor => simp only [step] at after; split at after <;> simp [reject,before] at after

theorem newly_recorded_execution {p : Policy} (s : State p) (a : Action) (e : Nat)
    (before : s.executed ≠ some e) (after : (step s a).state.executed = some e) :
    ∃ actor, a = .execute actor ∧ (step s a).accepted = true ∧ e = s.epoch := by
  cases a with
  | review raw actor => simp [step,assess,State.reviewed] at after
  | advance t => simp only [step] at after; split at after <;> simp [State.reviewed,reject,before] at after
  | revoke id actor => simp only [step] at after; split at after <;> simp [State.reviewed,reject,before] at after
  | assign i a b => simp only [step] at after; split at after <;> simp [reject,before] at after
  | discharge a r => simp only [step] at after; split at after <;> simp [reject,before] at after
  | execute actor =>
    simp only [step] at after
    split at after <;> rename_i h
    · exact ⟨actor,rfl,by simp [step,h],(Option.some.inj after).symm⟩
    · simp [reject,before] at after
  | effect a => simp only [step] at after; split at after <;> simp [reject,before] at after
  | finalize actor => simp only [step] at after; split at after <;> simp [reject,before] at after

theorem reviewed_identity {p : Policy} (s : State p) (i : Nat) (old : i < s.duties.next) :
    s.reviewed.duties.ledger.anchor = s.duties.ledger.anchor ∧
    s.reviewed.duties.ledger.origin i = s.duties.ledger.origin i ∧
    s.duties.next ≤ s.reviewed.duties.next := by
  unfold State.reviewed
  split
  · simp
  · exact ⟨rfl,(enrollment_origin _ _ _).2 i old,by simp [Duties.enroll]⟩

theorem step_epoch_monotone {p : Policy} (s : State p) (a : Action) :
    s.epoch ≤ (step s a).state.epoch := by
  cases a with
  | review raw actor => simp [step,assess,State.reviewed,proposedReview]
  | advance t => simp only [step]; split <;> simp [State.reviewed,reject]
  | revoke id actor => simp only [step]; split <;> simp [State.reviewed,reject]
  | assign i a b => simp only [step]; split <;> simp [reject]
  | discharge a r => simp only [step]; split <;> simp [reject]
  | execute a => simp only [step]; split <;> simp [reject]
  | effect a => simp only [step]; split <;> simp [reject]
  | finalize a => simp only [step]; split <;> simp [reject]

theorem step_keeps_old_origin {p : Policy} (s : State p) (a : Action) (i : Nat)
    (old : i < s.duties.next) :
    (step s a).state.duties.ledger.anchor = s.duties.ledger.anchor ∧
    (step s a).state.duties.ledger.origin i = s.duties.ledger.origin i ∧
    s.duties.next ≤ (step s a).state.duties.next := by
  cases a with
  | review raw actor =>
    have h := reviewed_identity (proposedReview s raw actor) i (by simpa [proposedReview] using old)
    simpa [step,assess,proposedReview] using h
  | advance t =>
    simp only [step]; split
    · exact reviewed_identity ({s with tick := t} : State p) i old
    · simp [reject]
  | revoke id actor =>
    simp only [step]; split
    · exact reviewed_identity ({s with revoked := id :: s.revoked} : State p) i old
    · simp [reject]
  | assign j a b => simp only [step]; split <;> simp [reject,Duties.assign,transfer]
  | discharge a r =>
    simp only [step]; split
    · simp only [Duties.discharge,IndependentAssetReview.close]
      split <;> simp
    · simp [reject]
  | execute a => simp only [step]; split <;> simp [reject]
  | effect a => simp only [step]; split <;> simp [reject]
  | finalize a => simp only [step]; split <;> simp [reject]

def run {p : Policy} (s : State p) : List Action → State p
  | [] => s
  | a :: as => run (step s a).state as

theorem no_closures_preserve_pending {p : Policy} (s : State p) (actions : List Action)
    (safe : ∀ a ∈ actions, ∀ actor r, a ≠ .discharge actor r)
    (i : Nat) (before : s.duties.ledger.pending i = true) :
    (run s actions).duties.ledger.pending i = true := by
  induction actions generalizing s with
  | nil => exact before
  | cons a as ih =>
    have ha : (step s a).state.duties.ledger.pending i = true := by
      by_cases h : (step s a).state.duties.ledger.pending i = true
      · exact h
      · have ⟨actor,r,he,_,_⟩ := step_removal_requires_closure s a i before (Bool.eq_false_iff.mpr h)
        exact False.elim (safe a List.mem_cons_self actor r he)
    exact ih _ (fun b hb => safe b (List.mem_cons_of_mem _ hb)) ha

theorem execution_trace_provenance {p : Policy} (s : State p) (actions : List Action) (e : Nat)
    (before : s.executed ≠ some e) (after : (run s actions).executed = some e) :
    ∃ pre post actor, actions = pre ++ .execute actor :: post ∧
      (step (run s pre) (.execute actor)).accepted = true ∧ (run s pre).epoch = e := by
  induction actions generalizing s with
  | nil => exact False.elim (before after)
  | cons a as ih =>
    by_cases h : (step s a).state.executed = some e
    · obtain ⟨actor,eq,ok,ep⟩ := newly_recorded_execution s a e before h
      subst a
      exact ⟨[],as,actor,rfl,ok,ep.symm⟩
    · obtain ⟨pre,post,actor,eq,ok,ep⟩ := ih _ h after
      exact ⟨a::pre,post,actor,by simp [eq],ok,ep⟩

theorem effect_trace_provenance {p : Policy} (s : State p) (actions : List Action) (e : Nat)
    (before : s.effected ≠ some e) (after : (run s actions).effected = some e) :
    ∃ pre post actor, actions = pre ++ .effect actor :: post ∧
      (step (run s pre) (.effect actor)).accepted = true ∧ (run s pre).epoch = e ∧
      (run s pre).executed = some e := by
  induction actions generalizing s with
  | nil => exact False.elim (before after)
  | cons a as ih =>
    by_cases h : (step s a).state.effected = some e
    · obtain ⟨actor,eq,ok,ex,ep⟩ := newly_recorded_effect s a e before h
      subst a
      exact ⟨[],as,actor,rfl,ok,ep.symm,by simpa [run,ep] using ex⟩
    · obtain ⟨pre,post,actor,eq,ok,ep,ex⟩ := ih _ h after
      exact ⟨a::pre,post,actor,by simp [eq],ok,ep,ex⟩

-- In an initialized trace, a successful finalization has actual prior
-- successful execution AND effect actions at the exact final context epoch.
theorem finalized_trace_has_actions (p : Policy) (actions : List Action) (actor : String)
    (ok : (step (run (initial p) actions) (.finalize actor)).accepted = true) :
    let s := run (initial p) actions
    (∃ pre post a, actions = pre ++ .execute a :: post ∧
      (step (run (initial p) pre) (.execute a)).accepted = true ∧ (run (initial p) pre).epoch = s.epoch) ∧
    (∃ pre post a, actions = pre ++ .effect a :: post ∧
      (step (run (initial p) pre) (.effect a)).accepted = true ∧ (run (initial p) pre).epoch = s.epoch) := by
  let s := run (initial p) actions
  have hf := (successful_finalization s actor ok).2
  obtain ⟨pre,post,a,he,ha,hep⟩ :=
    execution_trace_provenance (initial p) actions s.epoch (by simp [initial]) hf.2.2.1
  obtain ⟨pre',post',a',he',ha',hep',_⟩ :=
    effect_trace_provenance (initial p) actions s.epoch (by simp [initial]) hf.2.2.2.1
  exact ⟨⟨pre,post,a,he,ha,hep⟩,⟨pre',post',a',he',ha',hep'⟩⟩

theorem finalized_trace_ordered (p : Policy) (actions : List Action) (actor : String)
    (ok : (step (run (initial p) actions) (.finalize actor)).accepted = true) :
    ∃ pre middle post executor observer,
      actions = (pre ++ .execute executor :: middle) ++ .effect observer :: post ∧
      (step (run (initial p) pre) (.execute executor)).accepted = true ∧
      (step (run (initial p) (pre ++ .execute executor :: middle)) (.effect observer)).accepted = true ∧
      (run (initial p) pre).epoch = (run (initial p) actions).epoch ∧
      (run (initial p) (pre ++ .execute executor :: middle)).epoch = (run (initial p) actions).epoch := by
  let s := run (initial p) actions
  have hf := (successful_finalization s actor ok).2
  obtain ⟨beforeEffect,post,observer,hact,hobs,hepoch,hex⟩ :=
    effect_trace_provenance (initial p) actions s.epoch (by simp [initial]) hf.2.2.2.1
  obtain ⟨pre,middle,executor,hpre,hexe,he⟩ :=
    execution_trace_provenance (initial p) beforeEffect s.epoch (by simp [initial]) hex
  exact ⟨pre,middle,post,executor,observer,by rw [← hpre]; exact hact,hexe,
    by rw [← hpre]; exact hobs,he,by rw [← hpre]; exact hepoch⟩

end LifecycleRuntime


/-! ## Economics -/
namespace LifecycleRuntime
open Lean AssuranceEconomics AssetLifecycle IndependentAssetReview

-- All quantities are costs in one unit. A miss pays its attempted reuse work
-- AND the same independent direct verification cost. No savings are imputed
-- to a cache hit merely because it was called a reuse.
def directCost (hits misses d : Nat) : Nat := (hits+misses)*d
def reuseCost (setup hits misses hitCost missAttempt d : Nat) : Nat :=
  setup + hits*hitCost + misses*(missAttempt+d)

theorem strict_saving_exact (setup hits misses hitCost missAttempt d : Nat) :
    reuseCost setup hits misses hitCost missAttempt d < directCost hits misses d ↔
      setup + hits*hitCost + misses*missAttempt < hits*d := by
  simp only [reuseCost,directCost,Nat.add_mul,Nat.mul_add]
  omega

theorem zero_hits_no_strict_saving (setup misses hitCost missAttempt d : Nat) :
    ¬ reuseCost setup 0 misses hitCost missAttempt d < directCost 0 misses d := by
  rw [strict_saving_exact]; simp

theorem no_cheaper_hit_no_strict_saving (setup hits misses hitCost missAttempt d : Nat)
    (h : d ≤ hitCost) :
    ¬ reuseCost setup hits misses hitCost missAttempt d < directCost hits misses d := by
  rw [strict_saving_exact]
  have hm := Nat.mul_le_mul_left hits h
  omega

-- A new finite assurance asset can actually be reconstructed, using the
-- first positive and negative witnesses or the full current envelope.
def buildAsset {W : Type} (xs : List W) (g : W → Bool) : FiniteAsset W :=
  match xs.find? g, xs.find? (fun w => !g w) with
  | some p, some n => .hold p n
  | some _, none => .pass xs
  | none, some _ => .fail xs
  | none, none => .inconsistent []

theorem buildAsset_valid {W : Type} (xs : List W) (g : W → Bool) :
    Intrinsic (goal g) (buildAsset xs g).toAsset ∧ Applicable (possible xs) (buildAsset xs g).toAsset := by
  cases hp : xs.find? g <;> cases hn : xs.find? (fun w => !g w)
  · have h1 := List.find?_eq_none.mp hp
    have h2 := List.find?_eq_none.mp hn
    have empty : xs = [] := by
      cases xs with
      | nil => rfl
      | cons w ws =>
        have ha := h1 w List.mem_cons_self
        have hb := h2 w List.mem_cons_self
        simp at hb
        exact False.elim (ha hb)
    simp [buildAsset,hp,hn,empty,FiniteAsset.toAsset,Intrinsic,Applicable,possible,Complexity.Consistent]
  · rename_i n
    have h1 := List.find?_eq_none.mp hp
    have hm := List.mem_of_find?_eq_some hn
    simp only [buildAsset,hp,hn,FiniteAsset.toAsset,Intrinsic,Applicable,possible,goal,Complexity.Consistent]
    exact ⟨h1,⟨n,hm⟩,fun _ h => h⟩
  · rename_i p
    have h2 := List.find?_eq_none.mp hn
    have hm := List.mem_of_find?_eq_some hp
    simp only [buildAsset,hp,hn,FiniteAsset.toAsset,Intrinsic,Applicable,possible,goal,Complexity.Consistent]
    exact ⟨fun w hw => by simpa using h2 w hw,⟨p,hm⟩,fun _ h => h⟩
  · rename_i p n
    have h1 := List.find?_some hp
    have h2 := List.find?_some hn
    simp only [buildAsset,hp,hn,FiniteAsset.toAsset,Intrinsic,Applicable,possible,goal]
    exact ⟨⟨h1,by simpa using h2⟩,List.mem_of_find?_eq_some hp,List.mem_of_find?_eq_some hn⟩

theorem buildAsset_agrees_direct {W : Type} (xs : List W) (g : W → Bool) :
    (buildAsset xs g).toAsset.verdict = direct xs g :=
  meaning_unique (current_asset_sound _ (buildAsset_valid xs g).1 (buildAsset_valid xs g).2) (direct_sound xs g)

def rebuildQualified (p : Policy) (tick : Nat) (actor raw : String) (xs : List World) : Option Verdict :=
  if role p actor && grant p tick "review" actor raw && menuOK p xs then
    some (buildAsset (xs.map (project p.projection)) (predicate p.criterion)).toAsset.verdict
  else none

theorem rebuild_qualified_eq_direct (p : Policy) (tick : Nat) (actor raw : String) (xs : List World) :
    rebuildQualified p tick actor raw xs =
      (if role p actor && grant p tick "review" actor raw && menuOK p xs then
        some (direct (xs.map (project p.projection)) (predicate p.criterion)) else none) := by
  simp [rebuildQualified,buildAsset_agrees_direct]

def finiteAssetUnits {W : Type} : FiniteAsset W → Nat
  | .pass xs | .fail xs | .inconsistent xs => xs.length
  | .hold _ _ => 2

def rebuildWithSize (p : Policy) (tick : Nat) (actor raw : String) (xs : List World) :
    Option Verdict × Nat :=
  if role p actor && grant p tick "review" actor raw && menuOK p xs then
    let built := buildAsset (xs.map (project p.projection)) (predicate p.criterion)
    (some built.toAsset.verdict,finiteAssetUnits built)
  else (none,0)

theorem rebuild_size_verdict (p : Policy) (tick : Nat) (actor raw : String) (xs : List World) :
    (rebuildWithSize p tick actor raw xs).1 = rebuildQualified p tick actor raw xs := by
  unfold rebuildWithSize rebuildQualified
  split <;> rfl

def directContext (p : Policy) (xs : List World) : Option Verdict :=
  if menuOK p xs then some (direct (xs.map (project p.projection)) (predicate p.criterion))
  else none

-- The direct baseline does not need to validate a reusable proof object.
def directQualified (p : Policy) (tick : Nat) (actor raw : String) (xs : List World) : Option Verdict :=
  if role p actor && grant p tick "review" actor raw then directContext p xs else none

def cachedQualified {p : Policy} (tick : Nat) (actor : String) (xs : List World)
    (c : Certified p) : Option Verdict :=
  if reusable p xs tick actor c then some c.a.toAsset.verdict else none

theorem cached_success_direct_equal {p : Policy} (tick : Nat) (actor : String) (xs : List World)
    (c : Certified p) (v : Verdict) (h : cachedQualified tick actor xs c = some v) :
    directQualified p tick actor c.raw xs = some v := by
  unfold cachedQualified at h
  split at h <;> rename_i ok
  · have he := (reusable_exact xs tick actor c ok).2.2
    have hv : c.a.toAsset.verdict = v := Option.some.inj h
    simp only [reusable,Bool.and_eq_true] at ok
    simp [directQualified,directContext,ok.1.1.1,ok.1.1.2,ok.2,← he,hv]
  · contradiction

-- Exact-context memoization is a strong direct baseline, not a comparison
-- against a deliberately inefficient repeated recomputation.
structure DirectEntry (p : Policy) where
  xs : List World
  value : Option Verdict
  sound : value = directContext p xs

def directMemo {p : Policy} (xs : List World) : List (DirectEntry p) → Option (DirectEntry p)
  | [] => none
  | e :: es => if e.xs = xs then some e else directMemo xs es

theorem directMemo_sound {p : Policy} (xs : List World) (es : List (DirectEntry p))
    (e : DirectEntry p) (h : directMemo xs es = some e) :
    e.value = directContext p xs := by
  induction es with
  | nil => simp [directMemo] at h
  | cons a as ih =>
    by_cases ha : a.xs = xs
    · simp [directMemo,ha] at h
      subst e
      simpa [ha] using a.sound
    · exact ih (by simpa [directMemo,ha] using h)

end LifecycleRuntime


/-! ## RunnerLib -/
namespace LifecycleRuntime
open Lean AssuranceEconomics AssetLifecycle IndependentAssetReview

inductive InputAction where
  | reviewFile (path actor : String)
  | advance (tick : Nat)
  | revoke (id actor : String)
  | assign (source : Nat) (actor recipient : String)
  | discharge (actor : String) (permit : Permit)
  | execute (actor : String)
  | effect (actor : String)
  | finalize (actor : String)
  deriving Repr, FromJson, ToJson

def verdictName : Verdict → String
  | .pass => "PASS" | .fail => "FAIL" | .hold => "HOLD" | .inconsistent => "INCONSISTENT"

def parseFile (path : String) [FromJson α] : IO α := do
  let raw ← IO.FS.readFile path
  match Json.parse raw >>= fromJson? with
  | .ok a => pure a
  | .error e => throw (IO.userError (path ++ ": " ++ e))

def priorQualifiedCount (prior : List String) (raw : Option String) : Nat :=
  match raw with | none => 0 | some bytes => (prior.filter (· == bytes)).length

def actualRepeat (prior : List String) (raw : Option String) (accepted : Bool) : Bool :=
  accepted && raw.isSome && decide (0 < priorQualifiedCount prior raw)

def recordQualified (prior : List String) (raw : Option String) (accepted : Bool) : List String :=
  if accepted then match raw with | some bytes => bytes :: prior | none => prior else prior

theorem repeated_has_prior_exact_raw (prior : List String) (raw : Option String) (accepted : Bool)
    (h : actualRepeat prior raw accepted = true) :
    ∃ bytes, raw = some bytes ∧ bytes ∈ prior ∧ accepted = true := by
  cases raw with
  | none => simp [actualRepeat,priorQualifiedCount] at h
  | some bytes =>
    simp only [actualRepeat,priorQualifiedCount,Bool.and_eq_true,decide_eq_true_eq] at h
    have ne : prior.filter (· == bytes) ≠ [] := by
      intro eq; simp [eq] at h
    obtain ⟨b,hb⟩ := List.exists_mem_of_ne_nil _ ne
    have hm := List.mem_filter.mp hb
    have eq : b = bytes := beq_iff_eq.mp hm.2
    exact ⟨bytes,rfl,eq ▸ hm.1,h.1.1⟩

theorem rejected_not_recorded (prior : List String) (raw : Option String) :
    recordQualified prior raw false = prior := rfl

def runTrace (p : Policy) (inputs : List InputAction) : IO Unit := do
  let mut s := initial p
  let mut prior : List String := []
  let mut n := 0
  for input in inputs do
    n := n+1
    let (action,readRaw,readError) ← match input with
      | .reviewFile path actor => do
        try
          let raw ← IO.FS.readFile path
          pure (.review raw actor, some raw, none)
        catch e => pure (.review "" actor, none, some e.toString)
      | .advance t => pure (.advance t, none, none)
      | .revoke id actor => pure (.revoke id actor, none, none)
      | .assign i a b => pure (.assign i a b, none, none)
      | .discharge a r => pure (.discharge a r, none, none)
      | .execute a => pure (.execute a, none, none)
      | .effect a => pure (.effect a, none, none)
      | .finalize a => pure (.finalize a, none, none)
    let out := step s action
    let prev := priorQualifiedCount prior readRaw
    let repeated := actualRepeat prior readRaw out.accepted
    prior := recordQualified prior readRaw out.accepted
    s := out.state
    let xs := worlds p s.tick s.revoked
    let pending := (List.range s.duties.next).filter (fun i => s.duties.ledger.pending i)
    let owners := (List.range s.duties.next).map (fun i => (i,s.duties.ledger.owner i))
    let directOracle := direct xs (predicate p.criterion)
    let row := Json.mkObj [
      ("seq",toJson n), ("input",toJson input), ("accepted",toJson out.accepted),
      ("reason",toJson out.reason), ("tick",toJson s.tick), ("epoch",toJson s.epoch),
      ("readRaw",toJson readRaw), ("readError",toJson readError),
      ("cacheHit",toJson out.cacheHit), ("certifiedNow",toJson out.certifiedNow),
      ("priorQualifiedReviews",toJson prev), ("actualRepeat",toJson repeated),
      ("asset",toJson (s.asset.map (fun c => (c.doc.id,c.doc.version)))),
      ("assetVerdict",toJson (s.asset.map (fun c => verdictName c.a.toAsset.verdict))),
      ("qualified",toJson s.current), ("eligible",toJson s.pass),
      ("liveEvidence",toJson ((live p s.tick s.revoked).map (·.id))),
      ("worlds",toJson xs), ("directDiagnostic",toJson (verdictName directOracle)),
      ("menuOK",toJson (menuOK p xs)),
      ("applicable",toJson (s.asset.map (fun c => applicableCheck xs c.a))),
      ("reviewRole",toJson (role p s.reviewer)),
      ("reviewGrant",toJson (grant p s.tick "review" s.reviewer s.assetRaw)),
      ("pending",toJson pending), ("owners",toJson owners),
      ("origins",toJson ((List.range s.duties.next).map (fun i => (i,s.duties.ledger.origin i)))),
      ("executedEpoch",toJson s.executed), ("effectedEpoch",toJson s.effected)]
    IO.println row.compress

def cli (args : List String) : IO UInt32 := do
  match args with
  | [policy,commands] =>
    let p : Policy ← parseFile policy
    let actions : List InputAction ← parseFile commands
    runTrace p actions
    pure 0
  | ["schema"] =>
    IO.println (toJson (InputAction.reviewFile "assets/a.json" "auditor")).compress
    IO.println (toJson (InputAction.advance 2)).compress
    IO.println (toJson Criterion.total).compress
    IO.println (toJson (1,2)).compress
    IO.println (toJson (Kind.pass)).compress
    pure 0
  | _ =>
    IO.eprintln "usage: review policy.json commands.json"
    pure 2

end LifecycleRuntime


/-! ## Benchmark -/
namespace LifecycleRuntime
open Lean AssuranceEconomics AssetLifecycle IndependentAssetReview

def code : Option Verdict → Nat
  | none => 0
  | some .pass => 1
  | some .fail => 2
  | some .hold => 3
  | some .inconsistent => 4

-- Includes generation of current worlds and authorization in all paths.
-- Excludes disk I/O, process startup, logging and provider proof generation.
def bench (p : Policy) (raw : String) (mode : String) (n : Nat) : IO Json := do
  let start ← IO.monoNanosNow
  let mut cache : List (Certified p) := []
  let mut memo : List (DirectEntry p) := []
  let mut checksum := 0
  let mut outcomes : List Nat := []
  let mut certCalls := 0
  let mut certHits := 0
  let mut directCalls := 0
  let mut directHits := 0
  let mut rejected := 0
  let mut fallbackCalls := 0
  let mut buildCalls := 0
  let mut materializedUnits := 0
  let mut reuseAccepted := 0
  for i in [:n] do
    let t := i % 8
    let xs := worlds p t []
    let actor := "auditor"
    let mut out := none
    if mode = "direct" then
      directCalls := directCalls + 1
      out := directQualified p t actor raw xs
    else if mode = "direct_build" then
      buildCalls := buildCalls+1
      let (v,units) := rebuildWithSize p t actor raw xs
      out := v
      materializedUnits := materializedUnits+units
    else if mode = "direct_memo" then
      if role p actor && grant p t "review" actor raw then
        match directMemo xs memo with
        | some e => directHits := directHits+1; out := e.value
        | none =>
          directCalls := directCalls+1
          let e : DirectEntry p := ⟨xs,directContext p xs,rfl⟩
          memo := e :: memo
          out := e.value
    else
      let found := if mode = "asset_cache" then cacheLookup raw cache else none
      match found with
      | some c =>
        certHits := certHits+1
        out := cachedQualified t actor xs c
      | none =>
        certCalls := certCalls+1
        if let some c := certify p raw then
          if mode = "asset_cache" then cache := c :: cache
          out := cachedQualified t actor xs c
      if out.isNone then
        fallbackCalls := fallbackCalls+1
        buildCalls := buildCalls+1
        let (v,units) := rebuildWithSize p t actor raw xs
        out := v
        materializedUnits := materializedUnits+units
      else reuseAccepted := reuseAccepted+1
    checksum := checksum + code out
    outcomes := code out :: outcomes
    if out.isNone then rejected := rejected+1
  let stop ← IO.monoNanosNow
  pure (Json.mkObj [
    ("mode",toJson mode),("queries",toJson n),("elapsed_ns",toJson (stop-start)),
    ("checksum",toJson checksum),("outcomes",toJson outcomes.reverse),("rejected",toJson rejected),
    ("certifyCalls",toJson certCalls),("certCacheHits",toJson certHits),
    ("directCalls",toJson directCalls),("directContextHits",toJson directHits),
    ("fallbackCalls",toJson fallbackCalls),("buildCalls",toJson buildCalls),("materializedUnits",toJson materializedUnits),("reuseAccepted",toJson reuseAccepted)])

def benchMain (args : List String) : IO UInt32 := do
  match args with
  | [policy,path,count] =>
    let p : Policy ← parseFile policy
    let raw ← IO.FS.readFile path
    let n := count.toNat?.getD 0
    if n == 0 then throw (IO.userError "positive query count required")
    for rep in [:5] do
      let modes := ["direct","direct_memo","direct_build","asset_cold","asset_cache"]
      for j in [:5] do
        let m := modes[(j+rep)%5]!
        let row ← bench p raw m n
        IO.println ((Json.mkObj [("rep",toJson rep),("result",row)]).compress)
    pure 0
  | _ => pure 2

end LifecycleRuntime
