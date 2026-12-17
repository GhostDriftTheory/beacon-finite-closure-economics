import Std
import Lean

/-!
# Beacon × Finite Closure — Assurance Economics

A single-source, dependency-free formalization. See README.md and
research_report.md for the declared assumptions and quantitative scope.
All finite certificates are checked by the ordinary Lean kernel.
The automatic audit at the end permits only the three standard axioms.
-/

-- ============================================================================
-- Numeric
-- ============================================================================


namespace AssuranceEconomics.Numeric

/-! Exact rational dynamics use integer numerators and a positive denominator.
Each step multiplies the denominator by 9600: no rounded dynamics or assumed
divisibility. Physical coordinates are (u/den, -v/den). -/
structure State where
  den : Int
  u : Int
  v : Int
  deriving DecidableEq

def Invariant (s : State) : Prop :=
  0 < s.den ∧ 0 ≤ s.u ∧ 29393 * s.u ≤ 67192 * s.den ∧
  0 ≤ s.v ∧ 29393 * s.v ≤ 8 * s.den

def step (s : State) (a k : Int) : State :=
  ⟨9600 * s.den, a * s.u + s.v + 9600 * (s.den * k), s.u + a * s.v⟩

def zeroState : State := ⟨1, 0, 0⟩

theorem zero_invariant : Invariant zeroState := by
  simp [Invariant, zeroState]

theorem signed_step_invariant (s : State) (a k : Int)
    (ha : a = 1200 ∨ a = 1201) (hk : 0 ≤ k ∧ k ≤ 2)
    (hs : Invariant s) : Invariant (step s a k) := by
  have ks : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases ha with h | h <;> subst a <;>
    rcases ks with h | h | h <;> subst k
  all_goals simp only [Invariant, step] at *
  all_goals omega

theorem signed_step_residual (s : State) (a k : Int)
    (ha : a = 1200 ∨ a = 1201) (hk : 0 ≤ k ∧ k ≤ 2)
    (hs : Invariant s) :
    0 ≤ (step s a k).u - k * (step s a k).den ∧
    29393 * ((step s a k).u - k * (step s a k).den) ≤
      8406 * (step s a k).den := by
  have ks : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases ha with h | h <;> subst a <;>
    rcases ks with h | h | h <;> subst k
  all_goals simp only [Invariant, step] at *
  all_goals omega

def trajectory (mat : Nat → Fin 2) (code : Nat → Fin 3) : Nat → State
  | 0 => zeroState
  | n + 1 => step (trajectory mat code n) (1200 + (mat n).val) (code n).val

/-- Signed enclosure at every finite horizon, with arbitrary allowed switching. -/
theorem trajectory_invariant (mat : Nat → Fin 2) (code : Nat → Fin 3) (n : Nat) :
    Invariant (trajectory mat code n) := by
  induction n with
  | zero => exact zero_invariant
  | succ n ih =>
    apply signed_step_invariant _ _ _ _ _ ih
    · have h := (mat n).isLt; omega
    · have h := (code n).isLt; omega

/-- Half-grid physical infinity-norm thresholds agree with the input code. -/
theorem signed_threshold_iff (s : State) (a k q : Int)
    (ha : a = 1200 ∨ a = 1201) (hk : 0 ≤ k ∧ k ≤ 2)
    (hq : q = 0 ∨ q = 1) (hs : Invariant s) :
    (2 * (step s a k).u ≤ (2 * q + 1) * (step s a k).den ∧
      2 * (step s a k).v ≤ (2 * q + 1) * (step s a k).den) ↔ k ≤ q := by
  have hb := signed_step_invariant s a k ha hk hs
  have hr := signed_step_residual s a k ha hk hs
  have ks : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases hq with h | h <;> subst q <;>
    rcases ks with h | h | h <;> subst k
  all_goals simp only [Invariant] at hb
  all_goals omega

/-- Subtraction of synchronized linear updates; an application must supply
common matrices/denominators and a justified difference input. -/
theorem synchronized_difference (u v u' v' d a k l : Int) :
    (a*u + v + 9600*(d*k)) - (a*u' + v' + 9600*(d*l)) =
      a*(u-u') + (v-v') + 9600*(d*(k-l)) := by
  simp only [Int.mul_sub]
  omega

theorem residual_width_lt_half : (2 : Int) * 8406 < 29393 := by decide
theorem coarse_precision_margin : (3 : Int) * 8406 + 2 * 29393 < 3 * 29393 := by
  decide

/-- Cleared-denominator form of y/den ∈ [k - 1/3, k + R + 1/3]. -/
def CoarseBand (den y k : Int) : Prop :=
  -29393 * den ≤ 88179 * (y - den * k) ∧
  88179 * (y - den * k) ≤ 54611 * den

theorem coarse_report_band (r k den e y : Int)
    (hr : 0 ≤ r ∧ 29393 * r ≤ 8406 * den)
    (he : -den ≤ 3 * e ∧ 3 * e ≤ den)
    (hy : y = den * k + r + e) : CoarseBand den y k := by
  unfold CoarseBand
  omega

/-- One admitted report cannot encode two distinct input codes. -/
theorem coarse_report_separates (den y k l : Int) (hd : 0 < den)
    (hk : 0 ≤ k ∧ k ≤ 2) (hl : 0 ≤ l ∧ l ≤ 2)
    (h1 : CoarseBand den y k) (h2 : CoarseBand den y l) : k = l := by
  have ks : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  have ls : l = 0 ∨ l = 1 ∨ l = 2 := by omega
  rcases ks with h | h | h <;> subst k <;>
    rcases ls with h | h | h <;> subst l
  all_goals simp only [CoarseBand] at *
  all_goals omega

/-- Dynamics, measurement error and code recovery are linked in one proof. -/
theorem trajectory_report_decodes
    (mat : Nat → Fin 2) (code : Nat → Fin 3) (n : Nat) (e y l : Int)
    (he : -(trajectory mat code (n+1)).den ≤ 3*e ∧
      3*e ≤ (trajectory mat code (n+1)).den)
    (hy : y = (trajectory mat code (n+1)).u + e)
    (hl : 0 ≤ l ∧ l ≤ 2)
    (hband : CoarseBand (trajectory mat code (n+1)).den y l) :
    l = (code n).val := by
  have hs := trajectory_invariant mat code n
  have ha : (1200 : Int) + (mat n).val = 1200 ∨
      (1200 : Int) + (mat n).val = 1201 := by
    have hm := (mat n).isLt; omega
  have hk : 0 ≤ ((code n).val : Int) ∧ ((code n).val : Int) ≤ 2 := by
    have hc := (code n).isLt; omega
  have hr := signed_step_residual _ _ _ ha hk hs
  have hb := trajectory_invariant mat code (n+1)
  have trueBand : CoarseBand (trajectory mat code (n+1)).den y (code n).val := by
    apply coarse_report_band ((trajectory mat code (n+1)).u -
      (trajectory mat code (n+1)).den * (code n).val) _ _ e
    · simpa only [trajectory, Int.mul_comm] using hr
    · exact he
    · omega
  exact coarse_report_separates _ _ _ _ hb.1 hl hk hband trueBand

end AssuranceEconomics.Numeric

namespace AssuranceEconomics.Numeric

/-! ## Positive rescaling and arbitrary rational measurement errors

The original dynamics are exact: their denominator is `9600 ^ n`.  A physical
rational measurement need not lie on that particular grid.  Multiplying all
state numerators and the denominator by a positive integer changes no physical
coordinate.  The following results support any such common measurement grid.
`arbitrary_rational_error_report` explicitly constructs that grid for an error
`errorNum / errorDen`, with any positive integer `errorDen`.

No real-number library or real-analysis statement is used here.  Norm thresholds
remain cleared-denominator coordinate inequalities; their infinity-norm reading
uses the separately proved positive denominator and nonnegative signed state.
-/

theorem trajectory_denominator (mat : Nat → Fin 2) (code : Nat → Fin 3)
    (n : Nat) : (trajectory mat code n).den = (9600 : Int) ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change 9600 * (trajectory mat code n).den = (9600 : Int) ^ (n + 1)
    rw [ih, Int.pow_succ']

def rescale (factor : Int) (s : State) : State :=
  ⟨factor * s.den, factor * s.u, factor * s.v⟩

theorem invariant_rescale (factor : Int) (s : State) (hf : 0 < factor)
    (hs : Invariant s) : Invariant (rescale factor s) := by
  rcases hs with ⟨hd, hu, hub, hv, hvb⟩
  have hn : 0 ≤ factor := Int.le_of_lt hf
  refine ⟨Int.mul_pos hf hd, Int.mul_nonneg hn hu, ?_,
    Int.mul_nonneg hn hv, ?_⟩
  · have h := Int.mul_le_mul_of_nonneg_left hub hn
    simpa only [rescale, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm] using h
  · have h := Int.mul_le_mul_of_nonneg_left hvb hn
    simpa only [rescale, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm] using h

/-- Exact linear dynamics commute with a change of common denominator. -/
theorem rescale_step (factor : Int) (s : State) (a k : Int) :
    rescale factor (step s a k) = step (rescale factor s) a k := by
  cases s
  simp [rescale, step, Int.mul_add, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]

theorem rescale_residual_bound (factor : Int) (s : State) (k : Int)
    (hf : 0 < factor)
    (hr : 0 ≤ s.u - s.den * k ∧
      29393 * (s.u - s.den * k) ≤ 8406 * s.den) :
    0 ≤ (rescale factor s).u - (rescale factor s).den * k ∧
      29393 * ((rescale factor s).u - (rescale factor s).den * k) ≤
        8406 * (rescale factor s).den := by
  have hn : 0 ≤ factor := Int.le_of_lt hf
  have hlow := Int.mul_nonneg hn hr.1
  have hupp := Int.mul_le_mul_of_nonneg_left hr.2 hn
  constructor
  · simpa only [rescale, Int.mul_sub, Int.mul_assoc, Int.mul_comm,
      Int.mul_left_comm] using hlow
  · simpa only [rescale, Int.mul_sub, Int.sub_mul, Int.mul_assoc, Int.mul_comm,
      Int.mul_left_comm] using hupp

/-- Admissibility, not merely uniqueness: every authentic rescaled report has
the actual current input as an admitted code. -/
theorem trajectory_rescaled_report_band
    (mat : Nat → Fin 2) (code : Nat → Fin 3) (n : Nat)
    (factor e y : Int) (hf : 0 < factor)
    (he : -(factor * (trajectory mat code (n+1)).den) ≤ 3*e ∧
      3*e ≤ factor * (trajectory mat code (n+1)).den)
    (hy : y = factor * (trajectory mat code (n+1)).u + e) :
    CoarseBand (factor * (trajectory mat code (n+1)).den) y (code n).val := by
  have hs := trajectory_invariant mat code n
  have ha : (1200 : Int) + (mat n).val = 1200 ∨
      (1200 : Int) + (mat n).val = 1201 := by
    have hm := (mat n).isLt; omega
  have hk : 0 ≤ ((code n).val : Int) ∧ ((code n).val : Int) ≤ 2 := by
    have hc := (code n).isLt; omega
  have hr : 0 ≤ (trajectory mat code (n+1)).u -
      (trajectory mat code (n+1)).den * (code n).val ∧
      29393 * ((trajectory mat code (n+1)).u -
        (trajectory mat code (n+1)).den * (code n).val) ≤
          8406 * (trajectory mat code (n+1)).den := by
    simpa only [trajectory, Int.mul_comm] using signed_step_residual _ _ _ ha hk hs
  have hscaled := rescale_residual_bound factor (trajectory mat code (n+1))
    (code n).val hf hr
  apply coarse_report_band
    (factor * (trajectory mat code (n+1)).u -
      (factor * (trajectory mat code (n+1)).den) * (code n).val) _ _ e
  · exact hscaled
  · exact he
  · omega

/-- On any positive common grid, an admitted code is the actual current code. -/
theorem trajectory_rescaled_report_decodes
    (mat : Nat → Fin 2) (code : Nat → Fin 3) (n : Nat)
    (factor e y l : Int) (hf : 0 < factor)
    (he : -(factor * (trajectory mat code (n+1)).den) ≤ 3*e ∧
      3*e ≤ factor * (trajectory mat code (n+1)).den)
    (hy : y = factor * (trajectory mat code (n+1)).u + e)
    (hl : 0 ≤ l ∧ l ≤ 2)
    (hband : CoarseBand (factor * (trajectory mat code (n+1)).den) y l) :
    l = (code n).val := by
  have hd := Int.mul_pos hf (trajectory_invariant mat code (n+1)).1
  have hk : 0 ≤ ((code n).val : Int) ∧ ((code n).val : Int) ≤ 2 := by
    have hc := (code n).isLt; omega
  exact coarse_report_separates _ _ _ _ hd hl hk hband
    (trajectory_rescaled_report_band mat code n factor e y hf he hy)

/-- Every rational error with absolute value at most 1/3 has a common-grid
report. The actual code is admitted and is the unique admitted code in 0..2.
The two fractions are represented exactly by numerator/positive denominator. -/
theorem arbitrary_rational_error_report
    (mat : Nat → Fin 2) (code : Nat → Fin 3) (n : Nat)
    (errorNum errorDen : Int) (hd : 0 < errorDen)
    (he : -errorDen ≤ 3 * errorNum ∧ 3 * errorNum ≤ errorDen) :
    let s := trajectory mat code (n+1)
    let den := errorDen * s.den
    let report := errorDen * s.u + s.den * errorNum
    CoarseBand den report (code n).val ∧
      ∀ l, 0 ≤ l ∧ l ≤ 2 → CoarseBand den report l → l = (code n).val := by
  dsimp only
  have hs := (trajectory_invariant mat code (n+1)).1
  have hlo := Int.mul_le_mul_of_nonneg_left he.1 (Int.le_of_lt hs)
  have hup := Int.mul_le_mul_of_nonneg_left he.2 (Int.le_of_lt hs)
  have heCommon : -(errorDen * (trajectory mat code (n+1)).den) ≤
        3 * ((trajectory mat code (n+1)).den * errorNum) ∧
      3 * ((trajectory mat code (n+1)).den * errorNum) ≤
        errorDen * (trajectory mat code (n+1)).den := by
    constructor
    · simpa only [Int.mul_neg, Int.neg_mul, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm] using hlo
    · simpa only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm] using hup
  constructor
  · exact trajectory_rescaled_report_band mat code n errorDen _ _ hd heCommon rfl
  · intro l hl hb
    exact trajectory_rescaled_report_decodes mat code n errorDen _ _ l hd heCommon rfl hl hb

/-- All-horizon composition: authentic coarse measurement, unique decoding,
and the actual physical two-coordinate half-grid guarantee use the same code.
The state inequalities are the cleared-denominator infinity-norm condition. -/
theorem trajectory_report_threshold_iff
    (mat : Nat → Fin 2) (code : Nat → Fin 3) (n : Nat)
    (factor e y l q : Int) (hf : 0 < factor)
    (he : -(factor * (trajectory mat code (n+1)).den) ≤ 3*e ∧
      3*e ≤ factor * (trajectory mat code (n+1)).den)
    (hy : y = factor * (trajectory mat code (n+1)).u + e)
    (hl : 0 ≤ l ∧ l ≤ 2)
    (hband : CoarseBand (factor * (trajectory mat code (n+1)).den) y l)
    (hq : q = 0 ∨ q = 1) :
    (2 * (trajectory mat code (n+1)).u ≤
        (2*q+1) * (trajectory mat code (n+1)).den ∧
      2 * (trajectory mat code (n+1)).v ≤
        (2*q+1) * (trajectory mat code (n+1)).den) ↔ l ≤ q := by
  rw [trajectory_rescaled_report_decodes mat code n factor e y l hf he hy hl hband]
  have ha : (1200 : Int) + (mat n).val = 1200 ∨
      (1200 : Int) + (mat n).val = 1201 := by
    have hm := (mat n).isLt; omega
  have hk : 0 ≤ ((code n).val : Int) ∧ ((code n).val : Int) ≤ 2 := by
    have hc := (code n).isLt; omega
  exact signed_threshold_iff (trajectory mat code n) _ _ q ha hk hq
    (trajectory_invariant mat code n)

end AssuranceEconomics.Numeric


namespace AssuranceEconomics.Numeric

/-! ## Synchronized whole-trajectory differences

The two measured trajectories share every selected matrix and start at zero.
Their input difference must itself be the supplied nonnegative input code.
Under precisely those hypotheses the complete numerator difference is the
separately evolved difference trajectory, at every finite horizon.  This is
not a claim that arbitrary unsynchronized or unavailable counterfactual paths
can be subtracted operationally without evidence or acquisition cost.
-/

theorem synchronized_trajectory_difference
    (mat : Nat → Fin 2) (first second delta : Nat → Fin 3)
    (inputDifference : ∀ n, ((first n).val : Int) - ((second n).val : Int) =
      ((delta n).val : Int)) (n : Nat) :
    (trajectory mat first n).den = (trajectory mat second n).den ∧
    (trajectory mat first n).den = (trajectory mat delta n).den ∧
    (trajectory mat first n).u - (trajectory mat second n).u =
      (trajectory mat delta n).u ∧
    (trajectory mat first n).v - (trajectory mat second n).v =
      (trajectory mat delta n).v := by
  have numerators : ∀ n,
      (trajectory mat first n).u - (trajectory mat second n).u =
        (trajectory mat delta n).u ∧
      (trajectory mat first n).v - (trajectory mat second n).v =
        (trajectory mat delta n).v := by
    intro n
    induction n with
    | zero => simp [trajectory, zeroState]
    | succ n ih =>
      have secondDen : (trajectory mat second n).den =
          (trajectory mat first n).den := by rw [trajectory_denominator, trajectory_denominator]
      have deltaDen : (trajectory mat delta n).den =
          (trajectory mat first n).den := by rw [trajectory_denominator, trajectory_denominator]
      constructor
      · change
          ((1200 + (mat n).val) * (trajectory mat first n).u +
            (trajectory mat first n).v +
            9600 * ((trajectory mat first n).den * (first n).val)) -
          ((1200 + (mat n).val) * (trajectory mat second n).u +
            (trajectory mat second n).v +
            9600 * ((trajectory mat second n).den * (second n).val)) =
          (1200 + (mat n).val) * (trajectory mat delta n).u +
            (trajectory mat delta n).v +
            9600 * ((trajectory mat delta n).den * (delta n).val)
        rw [secondDen, deltaDen, synchronized_difference, ih.1, ih.2, inputDifference n]
      · change
          ((trajectory mat first n).u + (1200 + (mat n).val) * (trajectory mat first n).v) -
          ((trajectory mat second n).u + (1200 + (mat n).val) * (trajectory mat second n).v) =
          (trajectory mat delta n).u + (1200 + (mat n).val) * (trajectory mat delta n).v
        calc
          _ = ((trajectory mat first n).u - (trajectory mat second n).u) +
              (1200 + (mat n).val) *
                ((trajectory mat first n).v - (trajectory mat second n).v) := by
            rw [Int.mul_sub]
            omega
          _ = _ := by rw [ih.1, ih.2]
  refine ⟨?_, ?_, (numerators n).1, (numerators n).2⟩
  · rw [trajectory_denominator, trajectory_denominator]
  · rw [trajectory_denominator, trajectory_denominator]

/-- The actual synchronized difference obeys the same guarantee threshold as
its current difference input, rather than only an assumed abstract difference. -/
theorem synchronized_difference_threshold_iff
    (mat : Nat → Fin 2) (first second delta : Nat → Fin 3)
    (inputDifference : ∀ n, ((first n).val : Int) - ((second n).val : Int) =
      ((delta n).val : Int)) (n : Nat) (q : Int) (hq : q = 0 ∨ q = 1) :
    (2 * ((trajectory mat first (n+1)).u - (trajectory mat second (n+1)).u) ≤
        (2*q+1) * (trajectory mat first (n+1)).den ∧
      2 * ((trajectory mat first (n+1)).v - (trajectory mat second (n+1)).v) ≤
        (2*q+1) * (trajectory mat first (n+1)).den) ↔ ((delta n).val : Int) ≤ q := by
  have hd := synchronized_trajectory_difference mat first second delta inputDifference (n+1)
  rw [hd.2.1, hd.2.2.1, hd.2.2.2]
  have ha : (1200 : Int) + (mat n).val = 1200 ∨
      (1200 : Int) + (mat n).val = 1201 := by
    have hm := (mat n).isLt; omega
  have hk : 0 ≤ ((delta n).val : Int) ∧ ((delta n).val : Int) ≤ 2 := by
    have hc := (delta n).isLt; omega
  exact signed_threshold_iff (trajectory mat delta n) _ _ q ha hk hq
    (trajectory_invariant mat delta n)

end AssuranceEconomics.Numeric



-- ============================================================================
-- Complexity
-- ============================================================================


/-!
# Exact future summaries, consistent evidence, and retention

This fragment uses total transition functions: refusal and inconsistency, when
observable, must be included in the state/output types. A summary preserves the
specified future language, not every future language one may later introduce.
Named-source lower bounds below are injections, with no free external decoder
information. The final section proves retention for actual optional minima and
maxima of finite lists of natural-valued terms, including the empty case.
-/

namespace AssuranceEconomics.Complexity

universe u v w z

section Future

variable {S : Type u} {E : Type v} {O : Type w} {Z : Type z}

/-- Apply events in chronological list order. -/
def run (step : S → E → S) : S → List E → S
  | s, [] => s
  | s, e :: es => run step (step s e) es

theorem run_append (step : S → E → S) (s : S) (xs ys : List E) :
    run step s (xs ++ ys) = run step (run step s xs) ys := by
  induction xs generalizing s with
  | nil => rfl
  | cons e es ih => exact ih (step s e)

def FutureEq (step : S → E → S) (read : S → O) (s t : S) : Prop :=
  ∀ es, read (run step s es) = read (run step t es)

theorem futureEq_refl (step : S → E → S) (read : S → O) (s : S) :
    FutureEq step read s s := fun _ => rfl

theorem futureEq_symm {step : S → E → S} {read : S → O} {s t : S}
    (h : FutureEq step read s t) : FutureEq step read t s :=
  fun es => (h es).symm

theorem futureEq_trans {step : S → E → S} {read : S → O} {s t r : S}
    (hst : FutureEq step read s t) (htr : FutureEq step read t r) :
    FutureEq step read s r := fun es => (hst es).trans (htr es)

theorem futureEq_current {step : S → E → S} {read : S → O} {s t : S}
    (h : FutureEq step read s t) : read s = read t := h []

theorem futureEq_step {step : S → E → S} {read : S → O} {s t : S}
    (h : FutureEq step read s t) (e : E) :
    FutureEq step read (step s e) (step t e) := fun es => h (e :: es)

theorem futureEq_run {step : S → E → S} {read : S → O} {s t : S}
    (h : FutureEq step read s t) (history : List E) :
    FutureEq step read (run step s history) (run step t history) := by
  intro suffix
  simpa only [run_append] using h (history ++ suffix)

theorem futureEq_iff_current_and_successors
    {step : S → E → S} {read : S → O} {s t : S} :
    FutureEq step read s t ↔
      read s = read t ∧ ∀ e, FutureEq step read (step s e) (step t e) := by
  constructor
  · intro h
    exact ⟨futureEq_current h, futureEq_step h⟩
  · rintro ⟨hcurrent, hnext⟩ es
    cases es with
    | nil => exact hcurrent
    | cons e es => exact hnext e es

/-- A larger event language can only refine the future distinctions. -/
def RestrictedFutureEq (step : S → E → S) (read : S → O)
    (allowed : E → Prop) (s t : S) : Prop :=
  ∀ es, (∀ e, e ∈ es → allowed e) →
    read (run step s es) = read (run step t es)

theorem event_language_expansion_refines
    {step : S → E → S} {read : S → O} {small large : E → Prop}
    {s t : S} (hincl : ∀ e, small e → large e)
    (h : RestrictedFutureEq step read large s t) :
    RestrictedFutureEq step read small s t := by
  intro es hallowed
  exact h es (fun e he => hincl e (hallowed e he))

def UpdatesExactly (step : S → E → S) (summaryStep : Z → E → Z)
    (encode : S → Z) : Prop :=
  ∀ s e, encode (step s e) = summaryStep (encode s) e

def ReadsExactly (read : S → O) (summaryRead : Z → O)
    (encode : S → Z) : Prop := ∀ s, read s = summaryRead (encode s)

theorem summary_run_commutes
    {step : S → E → S} {summaryStep : Z → E → Z} {encode : S → Z}
    (h : UpdatesExactly step summaryStep encode) (s : S) (es : List E) :
    encode (run step s es) = run summaryStep (encode s) es := by
  induction es generalizing s with
  | nil => rfl
  | cons e es ih =>
    change encode (run step (step s e) es) =
      run summaryStep (summaryStep (encode s) e) es
    rw [ih, h s e]

theorem one_step_commutes_iff_all_traces
    {step : S → E → S} {summaryStep : Z → E → Z} {encode : S → Z} :
    UpdatesExactly step summaryStep encode ↔
      ∀ s es, encode (run step s es) = run summaryStep (encode s) es := by
  constructor
  · exact summary_run_commutes
  · intro h s e
    exact h s [e]

theorem summary_preserves_all_future_outputs
    {step : S → E → S} {summaryStep : Z → E → Z} {encode : S → Z}
    {read : S → O} {summaryRead : Z → O}
    (hu : UpdatesExactly step summaryStep encode)
    (hr : ReadsExactly read summaryRead encode) (s : S) (es : List E) :
    read (run step s es) = summaryRead (run summaryStep (encode s) es) := by
  rw [hr, summary_run_commutes hu]

theorem equal_summary_implies_futureEq
    {step : S → E → S} {summaryStep : Z → E → Z} {encode : S → Z}
    {read : S → O} {summaryRead : Z → O}
    (hu : UpdatesExactly step summaryStep encode)
    (hr : ReadsExactly read summaryRead encode) {s t : S}
    (heq : encode s = encode t) : FutureEq step read s t := by
  intro es
  rw [summary_preserves_all_future_outputs hu hr,
      summary_preserves_all_future_outputs hu hr, heq]

theorem exact_summary_requires_congruence
    {step : S → E → S} {summaryStep : Z → E → Z} {encode : S → Z}
    {read : S → O} {summaryRead : Z → O}
    (hu : UpdatesExactly step summaryStep encode)
    (hr : ReadsExactly read summaryRead encode) {s t : S}
    (heq : encode s = encode t) :
    read s = read t ∧ ∀ e, encode (step s e) = encode (step t e) := by
  constructor
  · rw [hr, hr, heq]
  · intro e
    rw [hu, hu, heq]

end Future

section Evidence

variable {W : Type u} {Evidence : Type v}

def Consistent (possible : W → Prop) : Prop := ∃ w, possible w

def EstablishedPass (possible goal : W → Prop) : Prop :=
  Consistent possible ∧ ∀ w, possible w → goal w

def EstablishedFail (possible goal : W → Prop) : Prop :=
  Consistent possible ∧ ∀ w, possible w → ¬ goal w

def Undetermined (possible goal : W → Prop) : Prop :=
  (∃ w, possible w ∧ goal w) ∧ (∃ w, possible w ∧ ¬ goal w)

theorem nested_consistent_preserves_pass
    {old new goal : W → Prop} (nested : ∀ w, new w → old w)
    (consistent : Consistent new) (established : EstablishedPass old goal) :
    EstablishedPass new goal :=
  ⟨consistent, fun w hw => established.2 w (nested w hw)⟩

theorem nested_consistent_preserves_fail
    {old new goal : W → Prop} (nested : ∀ w, new w → old w)
    (consistent : Consistent new) (established : EstablishedFail old goal) :
    EstablishedFail new goal :=
  ⟨consistent, fun w hw => established.2 w (nested w hw)⟩

theorem pass_and_fail_impossible {possible goal : W → Prop}
    (hp : EstablishedPass possible goal) (hf : EstablishedFail possible goal) :
    False := by
  obtain ⟨w, hw⟩ := hp.1
  exact hf.2 w hw (hp.2 w hw)

theorem empty_has_no_established_verdict (goal : W → Prop) :
    ¬ EstablishedPass (fun _ => False) goal ∧
      ¬ EstablishedFail (fun _ => False) goal := by
  constructor <;> rintro ⟨⟨w, hw⟩, _⟩ <;> exact hw

theorem consistent_undecided_has_both_witnesses
    {possible goal : W → Prop} (hc : Consistent possible)
    (hp : ¬ EstablishedPass possible goal)
    (hf : ¬ EstablishedFail possible goal) : Undetermined possible goal := by
  classical
  constructor
  · apply Classical.byContradiction
    intro h
    apply hf
    refine ⟨hc, ?_⟩
    intro w hw hg
    exact h ⟨w, hw, hg⟩
  · apply Classical.byContradiction
    intro h
    apply hp
    refine ⟨hc, ?_⟩
    intro w hw
    apply Classical.byContradiction
    intro hg
    exact h ⟨w, hw, hg⟩

def Compatible (accept : Evidence → W → Prop)
    (live : Evidence → Prop) (w : W) : Prop :=
  ∀ e, live e → accept e w

theorem evidence_addition_narrows_worlds
    {accept : Evidence → W → Prop} {old new : Evidence → Prop}
    (added : ∀ e, old e → new e) :
    ∀ w, Compatible accept new w → Compatible accept old w := by
  intro w hw e he
  exact hw e (added e he)

/-- Actual-world soundness supplies the nonempty condition, rather than hiding it. -/
theorem sound_addition_preserves_both_verdicts
    {accept : Evidence → W → Prop} {old new : Evidence → Prop}
    {goal : W → Prop} (actual : W)
    (added : ∀ e, old e → new e)
    (sound : ∀ e, new e → accept e actual) :
    (EstablishedPass (Compatible accept old) goal →
      EstablishedPass (Compatible accept new) goal) ∧
    (EstablishedFail (Compatible accept old) goal →
      EstablishedFail (Compatible accept new) goal) := by
  have hc : Consistent (Compatible accept new) := ⟨actual, sound⟩
  exact ⟨nested_consistent_preserves_pass (evidence_addition_narrows_worlds added) hc,
    nested_consistent_preserves_fail (evidence_addition_narrows_worlds added) hc⟩

theorem duplicate_evidence_has_no_effect
    (accept : Evidence → W → Prop) (es : List Evidence) (w : W) :
    (∀ e, e ∈ es ++ es → accept e w) ↔ (∀ e, e ∈ es → accept e w) := by
  simp

end Evidence

section NamedSources

variable {Source : Type u} {Code : Type v}

def SourceResponse (profile : Source → Bool) (live : Source → Prop) : Prop :=
  ∃ i, live i ∧ profile i = true

theorem singleton_response (profile : Source → Bool) (i : Source) :
    SourceResponse profile (fun j => j = i) ↔ profile i = true := by
  constructor
  · rintro ⟨j, rfl, hj⟩
    exact hj
  · intro hi
    exact ⟨i, rfl, hi⟩

/-- A source either says nothing, or certifies the good Boolean world `false`. -/
def SourceAccepts (profile : Source → Bool) (i : Source) (world : Bool) : Prop :=
  profile i = false ∨ world = false

theorem named_evidence_always_consistent (profile : Source → Bool)
    (live : Source → Prop) : Consistent (Compatible (SourceAccepts profile) live) :=
  ⟨false, fun _ _ => Or.inr rfl⟩

theorem bad_world_compatible_iff (profile : Source → Bool) (live : Source → Prop) :
    Compatible (SourceAccepts profile) live true ↔ ¬ SourceResponse profile live := by
  constructor
  · intro h ⟨i, hi, hpi⟩
    have hw := h i hi
    simp [SourceAccepts, hpi] at hw
  · intro hn i hi
    unfold SourceAccepts
    cases hpi : profile i with
    | false => exact Or.inl rfl
    | true => exact False.elim (hn ⟨i, hi, hpi⟩)

theorem source_response_is_exact_pass (profile : Source → Bool)
    (live : Source → Prop) :
    EstablishedPass (Compatible (SourceAccepts profile) live) (fun w => w = false)
      ↔ SourceResponse profile live := by
  classical
  constructor
  · intro hp
    apply Classical.byContradiction
    intro hn
    have hbad := (bad_world_compatible_iff profile live).2 hn
    have impossible : true = false := hp.2 true hbad
    cases impossible
  · rintro ⟨i, hi, hpi⟩
    refine ⟨named_evidence_always_consistent profile live, ?_⟩
    intro w hw
    have hsource := hw i hi
    simpa [SourceAccepts, hpi] using hsource

/-- Exact answers under independent retention force distinct profiles to have
distinct codes. Any archive needed by the decoder is part of `Code`. -/
theorem exact_withdrawal_answers_require_injective_encoding
    (encode : (Source → Bool) → Code)
    (decode : Code → (Source → Prop) → Prop)
    (correct : ∀ profile live, decode (encode profile) live ↔ SourceResponse profile live)
    {p q : Source → Bool} (heq : encode p = encode q) : p = q := by
  funext i
  have hresponse : SourceResponse p (fun j => j = i) ↔
      SourceResponse q (fun j => j = i) := by
    rw [← correct, ← correct, heq]
  have hbit : p i = true ↔ q i = true :=
    (singleton_response p i).symm.trans (hresponse.trans (singleton_response q i))
  cases hp : p i <;> cases hq : q i <;> simp_all

theorem distinct_profiles_have_distinguishing_withdrawal
    {p q : Source → Bool} (different : p ≠ q) :
    ∃ i, ¬ (SourceResponse p (fun j => j = i) ↔
      SourceResponse q (fun j => j = i)) := by
  classical
  apply Classical.byContradiction
  intro h
  apply different
  funext i
  have hi : SourceResponse p (fun j => j = i) ↔
      SourceResponse q (fun j => j = i) := by
    apply Classical.byContradiction
    intro hn
    exact h ⟨i, hn⟩
  have hb : p i = true ↔ q i = true := by
    simpa only [singleton_response] using hi
  cases hp : p i <;> cases hq : q i <;> simp_all

/-- A single named withdrawal changes only membership in the live-source set. -/
def revoke (live : Source → Prop) (removed : Source) (i : Source) : Prop :=
  live i ∧ i ≠ removed

theorem run_revoke_iff (live : Source → Prop) (removed : List Source) (i : Source) :
    run revoke live removed i ↔ live i ∧ i ∉ removed := by
  induction removed generalizing live with
  | nil => simp [run]
  | cons e es ih =>
    simp only [run, ih, revoke, List.mem_cons, not_or]
    exact and_assoc

/-- Retaining one source is an actual finite sequence of named withdrawals. -/
theorem finite_revoke_all_others (m : Nat) (i j : Fin m) :
    run revoke (fun _ => True)
      ((List.finRange m).filter (fun k => decide (k ≠ i))) j ↔ j = i := by
  simp [run_revoke_iff, List.finRange, List.mem_ofFn]

theorem finite_withdrawal_trace_reads_one_bit (m : Nat)
    (profile : Fin m → Bool) (i : Fin m) :
    SourceResponse profile (run revoke (fun _ => True)
      ((List.finRange m).filter (fun k => decide (k ≠ i)))) ↔ profile i = true := by
  unfold SourceResponse
  simp only [finite_revoke_all_others]
  exact singleton_response profile i

theorem distinct_finite_profiles_have_distinguishing_trace (m : Nat)
    {p q : Fin m → Bool} (different : p ≠ q) :
    ∃ removed : List (Fin m),
      ¬ (SourceResponse p (run revoke (fun _ => True) removed) ↔
        SourceResponse q (run revoke (fun _ => True) removed)) := by
  obtain ⟨i, hi⟩ := distinct_profiles_have_distinguishing_withdrawal different
  refine ⟨(List.finRange m).filter (fun k => decide (k ≠ i)), ?_⟩
  simpa only [finite_withdrawal_trace_reads_one_bit, singleton_response] using hi

/-- For finite named sources, the preceding injection embeds every one of the
Boolean profiles. The theorem itself does not conflate explicit support counts
with representation bits or claim a cardinality calculation was formalized. -/
theorem finite_named_profile_embedding (m : Nat)
    (encode : (Fin m → Bool) → Code)
    (decode : Code → (Fin m → Prop) → Prop)
    (correct : ∀ p live, decode (encode p) live ↔ SourceResponse p live) :
    ∀ p q, encode p = encode q → p = q := by
  intro p q h
  exact exact_withdrawal_answers_require_injective_encoding encode decode correct h

end NamedSources

section Retention

variable {Term : Type u} {Context : Type v}

/-- `none` is retained as a distinct result when no term is active. -/
def UpperEnvelope (terms : List Term) (value : Term → Nat) : Option Nat :=
  (terms.map value).min?

def LowerEnvelope (terms : List Term) (value : Term → Nat) : Option Nat :=
  (terms.map value).max?

theorem upperEnvelope_some_iff (terms : List Term) (value : Term → Nat) (u : Nat) :
    UpperEnvelope terms value = some u ↔
      (∃ t, t ∈ terms ∧ value t = u) ∧ (∀ t, t ∈ terms → u ≤ value t) := by
  simp only [UpperEnvelope, List.min?_eq_some_iff']
  constructor
  · rintro ⟨hmem, hbound⟩
    exact ⟨List.mem_map.1 hmem, fun t ht => hbound (value t) (List.mem_map.2 ⟨t, ht, rfl⟩)⟩
  · rintro ⟨hmem, hbound⟩
    refine ⟨List.mem_map.2 hmem, ?_⟩
    intro n hn
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hn
    exact hbound t ht

theorem lowerEnvelope_some_iff (terms : List Term) (value : Term → Nat) (l : Nat) :
    LowerEnvelope terms value = some l ↔
      (∃ t, t ∈ terms ∧ value t = l) ∧ (∀ t, t ∈ terms → value t ≤ l) := by
  simp only [LowerEnvelope, List.max?_eq_some_iff']
  constructor
  · rintro ⟨hmem, hbound⟩
    exact ⟨List.mem_map.1 hmem, fun t ht => hbound (value t) (List.mem_map.2 ⟨t, ht, rfl⟩)⟩
  · rintro ⟨hmem, hbound⟩
    refine ⟨List.mem_map.2 hmem, ?_⟩
    intro n hn
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hn
    exact hbound t ht

/-- Exact retention of a finite attained minimum is precisely a hitting condition. -/
theorem upper_retention_iff_hit_attainer
    (terms kept : List Term) (value : Term → Nat)
    (subset : ∀ t, t ∈ kept → t ∈ terms) :
    UpperEnvelope kept value = UpperEnvelope terms value ↔
      ∀ u, UpperEnvelope terms value = some u →
        ∃ t, t ∈ kept ∧ value t = u := by
  constructor
  · intro heq u hu
    exact ((upperEnvelope_some_iff kept value u).1 (heq.trans hu)).1
  · intro hits
    cases henv : UpperEnvelope terms value with
    | none =>
      have ht : terms = [] := by simpa [UpperEnvelope] using henv
      have hk : kept = [] := by
        cases kept with
        | nil => rfl
        | cons t ts =>
          have bad := subset t (by simp)
          simp [ht] at bad
      simp [ht, hk, UpperEnvelope]
    | some u =>
      apply (upperEnvelope_some_iff kept value u).2
      exact ⟨hits u henv, fun t ht =>
        ((upperEnvelope_some_iff terms value u).1 henv).2 t (subset t ht)⟩

theorem lower_retention_iff_hit_attainer
    (terms kept : List Term) (value : Term → Nat)
    (subset : ∀ t, t ∈ kept → t ∈ terms) :
    LowerEnvelope kept value = LowerEnvelope terms value ↔
      ∀ l, LowerEnvelope terms value = some l →
        ∃ t, t ∈ kept ∧ value t = l := by
  constructor
  · intro heq l hl
    exact ((lowerEnvelope_some_iff kept value l).1 (heq.trans hl)).1
  · intro hits
    cases henv : LowerEnvelope terms value with
    | none =>
      have ht : terms = [] := by simpa [LowerEnvelope] using henv
      have hk : kept = [] := by
        cases kept with
        | nil => rfl
        | cons t ts =>
          have bad := subset t (by simp)
          simp [ht] at bad
      simp [ht, hk, LowerEnvelope]
    | some l =>
      apply (lowerEnvelope_some_iff kept value l).2
      exact ⟨hits l henv, fun t ht =>
        ((lowerEnvelope_some_iff terms value l).1 henv).2 t (subset t ht)⟩

/-- Contexts may encode all declared withdrawals and queries. They are fixed
before pruning; this theorem supplies no free context enumeration or optimizer. -/
theorem all_context_envelopes_iff_hitting
    (active retained : Context → List Term) (value : Context → Term → Nat)
    (subset : ∀ z t, t ∈ retained z → t ∈ active z) :
    (∀ z, UpperEnvelope (retained z) (value z) = UpperEnvelope (active z) (value z) ∧
      LowerEnvelope (retained z) (value z) = LowerEnvelope (active z) (value z)) ↔
    (∀ z, (∀ u, UpperEnvelope (active z) (value z) = some u →
        ∃ t, t ∈ retained z ∧ value z t = u) ∧
      (∀ l, LowerEnvelope (active z) (value z) = some l →
        ∃ t, t ∈ retained z ∧ value z t = l)) := by
  constructor <;> intro h z
  · exact ⟨(upper_retention_iff_hit_attainer _ _ _ (subset z)).1 (h z).1,
      (lower_retention_iff_hit_attainer _ _ _ (subset z)).1 (h z).2⟩
  · exact ⟨(upper_retention_iff_hit_attainer _ _ _ (subset z)).2 (h z).1,
      (lower_retention_iff_hit_attainer _ _ _ (subset z)).2 (h z).2⟩

end Retention

/-- A checked finite counterexample, not a general cardinality theorem: the
possible values `{0,2}` and `{0,1,2}` have equal endpoints. The common consistent
evidence `c ≤ 1` makes the first establish `c = 0`, while the second has both a
good and a bad witness. Thus endpoint equality is not stable under evidence
addition, even without any inconsistent intermediate state. -/
theorem equal_endpoints_diverge_after_consistent_evidence :
    ([0, 2] : List Nat).min? = ([0, 1, 2] : List Nat).min? ∧
    ([0, 2] : List Nat).max? = ([0, 1, 2] : List Nat).max? ∧
    EstablishedPass
      (fun c : Fin 3 => (c.val = 0 ∨ c.val = 2) ∧ c.val ≤ 1)
      (fun c => c.val = 0) ∧
    Undetermined (fun c : Fin 3 => c.val ≤ 1) (fun c => c.val = 0) := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · refine ⟨⟨0, by decide⟩, ?_⟩
    intro c hc
    omega
  · exact ⟨⟨0, by decide⟩, ⟨1, by decide⟩⟩

end AssuranceEconomics.Complexity


-- ============================================================================
-- Endpoint
-- ============================================================================


/-!
# Exact endpoint compression for the restricted three-value language

Seven actual nonempty subsets of `{0,1,2}` are represented by masks 1 through 7.
The permitted events are precisely the ten nondecreasing maps on these values.
Queries ask whether all possible values satisfy threshold 0 or threshold 1.
Evidence intersection, selective source withdrawal, and individual-object
queries are outside this language. No many-object independence claim is hidden
in the one-group result below.
-/

namespace AssuranceEconomics.Endpoint

/-- Finite quantifier decisions are recursively constructed, then kernel reduced. -/
private def allFinDecidable : (n : Nat) → (p : Fin n → Prop) →
    [DecidablePred p] → Decidable (∀ i, p i)
  | 0, _, _ => isTrue (fun i => Fin.elim0 i)
  | n + 1, p, _ =>
    letI := allFinDecidable n (fun i => p i.succ)
    decidable_of_iff _ Fin.forall_fin_succ.symm

private def existsFinDecidable : (n : Nat) → (p : Fin n → Prop) →
    [DecidablePred p] → Decidable (∃ i, p i)
  | 0, _, _ => isFalse (fun ⟨i, _⟩ => Fin.elim0 i)
  | n + 1, p, _ =>
    letI := existsFinDecidable n (fun i => p i.succ)
    decidable_of_iff _ Fin.exists_fin_succ.symm

local instance (n : Nat) (p : Fin n → Prop) [DecidablePred p] :
    Decidable (∀ i, p i) := allFinDecidable n p
local instance (n : Nat) (p : Fin n → Prop) [DecidablePred p] :
    Decidable (∃ i, p i) := existsFinDecidable n p

abbrev Value := Fin 3
abbrev Possible := Fin 7
abbrev Summary := Fin 6
abbrev Event := Fin 10
abbrev Query := Fin 2

inductive Verdict where
  | pass | fail | hold | inconsistent
  deriving DecidableEq, Repr

def worlds (s : Possible) : List Value :=
  [0, 1, 2].filter (fun c => (s.val + 1).testBit c.val)

/-- Enumeration in endpoint order: 00, 01, 02, 11, 12, 22. -/
def endpoints (a : Summary) : Value × Value :=
  match a.val with
  | 0 => (0, 0) | 1 => (0, 1) | 2 => (0, 2)
  | 3 => (1, 1) | 4 => (1, 2) | _ => (2, 2)

def project (s : Possible) : Summary :=
  match s.val with
  | 0 => 0 | 1 => 3 | 2 => 1 | 3 => 5 | 4 => 2 | 5 => 4 | _ => 2

def encodeEndpoints (lo hi : Value) : Summary :=
  if lo = 0 then (if hi = 0 then 0 else if hi = 1 then 1 else 2)
  else if lo = 1 then (if hi = 1 then 3 else 4) else 5

/-- This normalizes a nonempty list as a subset. Its empty-list branch is never
used by `image`, whose nonempty input and total value map are checked below. -/
def encodeWorlds (xs : List Value) : Possible :=
  if 0 ∈ xs then
    if 1 ∈ xs then (if 2 ∈ xs then 6 else 2)
    else if 2 ∈ xs then 4 else 0
  else if 1 ∈ xs then (if 2 ∈ xs then 5 else 1) else 3

/-- The ten rows are 000, 001, 002, 011, 012, 022, 111, 112, 122, 222. -/
def mapValue (m : Event) (c : Value) : Value :=
  let row : Value × Value × Value := match m.val with
    | 0 => (0, 0, 0) | 1 => (0, 0, 1) | 2 => (0, 0, 2)
    | 3 => (0, 1, 1) | 4 => (0, 1, 2) | 5 => (0, 2, 2)
    | 6 => (1, 1, 1) | 7 => (1, 1, 2) | 8 => (1, 2, 2) | _ => (2, 2, 2)
  if c = 0 then row.1 else if c = 1 then row.2.1 else row.2.2

def image (s : Possible) (m : Event) : Possible :=
  encodeWorlds ((worlds s).map (mapValue m))

def summaryStep (a : Summary) (m : Event) : Summary :=
  encodeEndpoints (mapValue m (endpoints a).1) (mapValue m (endpoints a).2)

def judge (xs : List Value) (q : Query) : Verdict :=
  if xs.isEmpty then .inconsistent
  else if xs.all (fun c => c.val ≤ q.val) then .pass
  else if xs.all (fun c => q.val < c.val) then .fail else .hold

def summaryRead (a : Summary) (q : Query) : Verdict :=
  if (endpoints a).2.val ≤ q.val then .pass
  else if q.val < (endpoints a).1.val then .fail else .hold

theorem worlds_nonempty : ∀ s : Possible, ∃ c : Value, c ∈ worlds s := by decide

theorem distinct_masks_are_distinct_sets : ∀ s t : Possible,
    (∀ c : Value, c ∈ worlds s ↔ c ∈ worlds t) → s = t := by decide

theorem endpoints_are_actual_extrema : ∀ s : Possible,
    ((worlds s).map Fin.val).min? = some (endpoints (project s)).1.val ∧
    ((worlds s).map Fin.val).max? = some (endpoints (project s)).2.val := by decide

theorem image_is_exact_set_image : ∀ s m c,
    c ∈ worlds (image s m) ↔ c ∈ (worlds s).map (mapValue m) := by decide

theorem every_event_is_nondecreasing : ∀ m : Event, ∀ a b : Value,
    a.val ≤ b.val → (mapValue m a).val ≤ (mapValue m b).val := by decide

/-- Completeness of the event list; arbitrary nondecreasing functions are covered. -/
theorem every_nondecreasing_map_is_an_event (f : Value → Value)
    (hmono : ∀ a b, a.val ≤ b.val → (f a).val ≤ (f b).val) :
    ∃ m : Event, ∀ c, mapValue m c = f c := by
  have table : ∀ a b c : Value, a.val ≤ b.val → b.val ≤ c.val →
      ∃ m : Event, mapValue m 0 = a ∧ mapValue m 1 = b ∧ mapValue m 2 = c := by decide
  obtain ⟨m, hm⟩ := table (f 0) (f 1) (f 2) (hmono 0 1 (by decide))
    (hmono 1 2 (by decide))
  refine ⟨m, ?_⟩
  intro c
  have hc : c = 0 ∨ c = 1 ∨ c = 2 := by
    have h : ∀ c : Value, c = 0 ∨ c = 1 ∨ c = 2 := by decide
    exact h c
  rcases hc with rfl | rfl | rfl
  · exact hm.1
  · exact hm.2.1
  · exact hm.2.2

theorem summary_read_exact : ∀ s q, judge (worlds s) q = summaryRead (project s) q :=
  by decide

theorem summary_step_exact : ∀ s m, project (image s m) = summaryStep (project s) m :=
  by decide

theorem all_six_summaries_reachable : ∀ a : Summary, ∃ s : Possible, project s = a :=
  by decide

theorem two_queries_distinguish_all_summaries : ∀ a b : Summary,
    summaryRead a 0 = summaryRead b 0 → summaryRead a 1 = summaryRead b 1 → a = b :=
  by decide

def run {State EventType : Type} (step : State → EventType → State) :
    State → List EventType → State
  | s, [] => s
  | s, m :: ms => run step (step s m) ms

theorem all_future_summary_exact (s : Possible) (ms : List Event) :
    project (run image s ms) = run summaryStep (project s) ms := by
  induction ms generalizing s with
  | nil => rfl
  | cons m ms ih =>
    change project (run image (image s m) ms) =
      run summaryStep (summaryStep (project s) m) ms
    rw [ih, summary_step_exact]

theorem all_future_outputs_exact (s : Possible) (ms : List Event) (q : Query) :
    judge (worlds (run image s ms)) q = summaryRead (run summaryStep (project s) ms) q := by
  rw [summary_read_exact, all_future_summary_exact]

/-- Together with surjectivity onto `Fin 6`, this is the exact six-class result. -/
theorem future_equivalence_iff_same_summary (s t : Possible) :
    (∀ ms q, judge (worlds (run image s ms)) q =
      judge (worlds (run image t ms)) q) ↔ project s = project t := by
  constructor
  · intro h
    apply two_queries_distinguish_all_summaries
    · simpa only [run, summary_read_exact] using h [] 0
    · simpa only [run, summary_read_exact] using h [] 1
  · intro heq ms q
    rw [all_future_outputs_exact, all_future_outputs_exact, heq]

/-- Any exact encoder for this language must distinguish representatives of all
six endpoint states; its code space cannot merge two distinct endpoint states. -/
theorem exact_encoder_distinguishes_endpoint_states
    {Code : Type} (encode : Possible → Code)
    (decode : Code → List Event → Query → Verdict)
    (correct : ∀ s ms q, decode (encode s) ms q = judge (worlds (run image s ms)) q)
    {s t : Possible} (heq : encode s = encode t) : project s = project t := by
  apply (future_equivalence_iff_same_summary s t).1
  intro ms q
  rw [← correct, ← correct, heq]

/-! Independent endpoint coordinates. The aggregate interface reports PASS when
all coordinates pass, FAIL when some coordinate fails, and HOLD otherwise.
This is an explicit interface; individual-object aggregation is not proved here. -/

def groupStep {g : Nat} (s : Fin g → Summary) (event : Fin g × Event) : Fin g → Summary :=
  fun i => if i = event.1 then summaryStep (s i) event.2 else s i

def groupRead {g : Nat} (s : Fin g → Summary) (q : Query) : Verdict :=
  if ∀ i, summaryRead (s i) q = .pass then .pass
  else if ∃ i, summaryRead (s i) q = .fail then .fail else .hold

theorem constant_zero_event : ∀ a : Summary, summaryStep a 0 = 0 := by decide

theorem zero_summary_passes : ∀ q : Query, summaryRead 0 q = .pass := by decide

theorem group_read_isolated {g : Nat} (i : Fin g) (a : Summary) (q : Query) :
    groupRead (fun j => if j = i then a else 0) q = summaryRead a q := by
  have hp : (∀ j : Fin g, summaryRead (if j = i then a else 0) q = .pass) ↔
      summaryRead a q = .pass := by
    constructor
    · intro h
      simpa using h i
    · intro h j
      by_cases hj : j = i
      · simp [hj, h]
      · simp [hj, zero_summary_passes]
  have hf : (∃ j : Fin g, summaryRead (if j = i then a else 0) q = .fail) ↔
      summaryRead a q = .fail := by
    constructor
    · rintro ⟨j, h⟩
      by_cases hj : j = i
      · simpa [hj] using h
      · simp [hj, zero_summary_passes] at h
    · intro h
      exact ⟨i, by simpa using h⟩
  unfold groupRead
  simp only [hp, hf]
  have normalize : ∀ a : Summary, ∀ q : Query,
      (if summaryRead a q = .pass then Verdict.pass
       else if summaryRead a q = .fail then .fail else .hold) = summaryRead a q := by decide
  exact normalize a q

theorem reset_sequence_at_coordinate {g : Nat} (s : Fin g → Summary)
    (reset : List (Fin g)) (j : Fin g) :
    run groupStep s (reset.map (fun i => (i, 0))) j =
      if j ∈ reset then 0 else s j := by
  induction reset generalizing s with
  | nil => simp [run]
  | cons i rest ih =>
    simp only [List.map_cons, run, ih, groupStep]
    by_cases hji : j = i <;> by_cases hjr : j ∈ rest <;>
      simp [hji, hjr, constant_zero_event]

def isolationEvents {g : Nat} (i : Fin g) : List (Fin g × Event) :=
  ((List.finRange g).filter (fun j => decide (j ≠ i))).map (fun j => (j, 0))

theorem isolation_events_work {g : Nat} (s : Fin g → Summary) (i : Fin g) :
    run groupStep s (isolationEvents i) = (fun j => if j = i then s i else 0) := by
  funext j
  unfold isolationEvents
  rw [reset_sequence_at_coordinate]
  by_cases hj : j = i <;> simp [List.mem_filter, List.finRange, List.mem_ofFn, hj]

/-- Every different endpoint vector is separable using permitted group resets
and one of the two aggregate queries, for every number of coordinates. -/
theorem all_group_endpoint_vectors_distinguishable {g : Nat}
    {s t : Fin g → Summary}
    (h : ∀ events q, groupRead (run groupStep s events) q =
      groupRead (run groupStep t events) q) : s = t := by
  funext i
  apply two_queries_distinguish_all_summaries
  · simpa only [isolation_events_work, group_read_isolated] using h (isolationEvents i) 0
  · simpa only [isolation_events_work, group_read_isolated] using h (isolationEvents i) 1

def rawGroupStep {g : Nat} (s : Fin g → Possible) (event : Fin g × Event) : Fin g → Possible :=
  fun i => if i = event.1 then image (s i) event.2 else s i

def projectGroups {g : Nat} (s : Fin g → Possible) : Fin g → Summary :=
  fun i => project (s i)

theorem group_projection_commutes {g : Nat} (s : Fin g → Possible)
    (event : Fin g × Event) :
    projectGroups (rawGroupStep s event) = groupStep (projectGroups s) event := by
  funext i
  by_cases hi : i = event.1 <;>
    simp [projectGroups, rawGroupStep, groupStep, hi, summary_step_exact]

theorem all_future_group_projection_exact {g : Nat} (s : Fin g → Possible)
    (events : List (Fin g × Event)) :
    projectGroups (run rawGroupStep s events) = run groupStep (projectGroups s) events := by
  induction events generalizing s with
  | nil => rfl
  | cons event events ih =>
    change projectGroups (run rawGroupStep (rawGroupStep s event) events) =
      run groupStep (groupStep (projectGroups s) event) events
    rw [ih, group_projection_commutes]

def representative (a : Summary) : Possible :=
  match a.val with
  | 0 => 0 | 1 => 2 | 2 => 4 | 3 => 1 | 4 => 5 | _ => 3

theorem representative_projects_back : ∀ a : Summary, project (representative a) = a :=
  by decide

theorem every_group_summary_vector_reachable {g : Nat} (a : Fin g → Summary) :
    ∃ s : Fin g → Possible, projectGroups s = a := by
  refine ⟨fun i => representative (a i), ?_⟩
  funext i
  exact representative_projects_back (a i)

/-- Exact quotient for the explicitly defined aggregate endpoint interface:
the code type is `Fin g → Fin 6`. This does not identify individual objects
inside a group or remove correlations that an application must preserve. -/
theorem group_future_equivalence_iff_same_summary {g : Nat} (s t : Fin g → Possible) :
    (∀ events q, groupRead (projectGroups (run rawGroupStep s events)) q =
      groupRead (projectGroups (run rawGroupStep t events)) q) ↔
      projectGroups s = projectGroups t := by
  constructor
  · intro h
    apply all_group_endpoint_vectors_distinguishable
    intro events q
    simpa only [all_future_group_projection_exact] using h events q
  · intro heq events q
    rw [all_future_group_projection_exact, all_future_group_projection_exact, heq]

end AssuranceEconomics.Endpoint


-- ============================================================================
-- Interface
-- ============================================================================


/-!
# Goal-derived configuration and preservation of policy choices

The parameters below are declared requirements, authenticated context, and
permitted outcomes. No theorem infers a user's values or proves that an external
certificate, sensor, or authority is authentic. In particular, checker soundness
gives optimality only among accepted candidates; checker completeness is absent.

Predicates represent sets, so this file needs only Std. The decoder existence
and strategy existence proofs use Lean's standard classical choice. They do not
give algorithms for discovering permissions or for measuring cognitive burden.
-/

namespace AssuranceEconomics.Interface

/-! ## Finite configuration search, relative to a sound checker -/

/-- An authorized natural-number cost and deterministic tie rule select a
minimum-cost accepted candidate. Equal costs prefer the earlier list entry. -/
def selectConfig {D : Type} (accept : D → Bool) (cost : D → Nat) :
    List D → Option D
  | [] => none
  | d :: ds =>
    if accept d then
      match selectConfig accept cost ds with
      | none => some d
      | some e => if cost d ≤ cost e then some d else some e
    else selectConfig accept cost ds

theorem selectConfig_none_rejects {D : Type} (accept : D → Bool)
    (cost : D → Nat) (ds : List D)
    (hnone : selectConfig accept cost ds = none) :
    ∀ d ∈ ds, accept d = false := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    cases hd : accept d with
    | false =>
      have ht : selectConfig accept cost ds = none := by
        simpa [selectConfig, hd] using hnone
      intro e he
      rcases List.mem_cons.mp he with he | he
      · simpa [he] using hd
      · exact ih ht e he
    | true =>
      cases hs : selectConfig accept cost ds with
      | none => simp [selectConfig, hd, hs] at hnone
      | some e =>
        by_cases hde : cost d ≤ cost e <;>
          simp [selectConfig, hd, hs, hde] at hnone

theorem selectConfig_spec {D : Type} (accept : D → Bool) (cost : D → Nat)
    (ds : List D) (chosen : D)
    (h : selectConfig accept cost ds = some chosen) :
    chosen ∈ ds ∧ accept chosen = true ∧
      ∀ d ∈ ds, accept d = true → cost chosen ≤ cost d := by
  induction ds generalizing chosen with
  | nil => simp [selectConfig] at h
  | cons d ds ih =>
    cases hd : accept d with
    | false =>
      have ht : selectConfig accept cost ds = some chosen := by
        simpa [selectConfig, hd] using h
      obtain ⟨hmem, hacc, hmin⟩ := ih chosen ht
      refine ⟨List.mem_cons_of_mem d hmem, hacc, ?_⟩
      intro e he hae
      rcases List.mem_cons.mp he with he | he
      · subst e
        simp [hd] at hae
      · exact hmin e he hae
    | true =>
      cases hs : selectConfig accept cost ds with
      | none =>
        have hc : d = chosen := by simpa [selectConfig, hd, hs] using h
        subst chosen
        refine ⟨by simp, hd, ?_⟩
        intro e he hae
        rcases List.mem_cons.mp he with he | he
        · subst e; exact Nat.le_refl _
        · have hf := selectConfig_none_rejects accept cost ds hs e he
          simp [hae] at hf
      | some e =>
        have heSpec := ih e hs
        by_cases hde : cost d ≤ cost e
        · have hc : d = chosen := by
            simpa [selectConfig, hd, hs, hde] using h
          subst chosen
          refine ⟨by simp, hd, ?_⟩
          intro x hx hax
          rcases List.mem_cons.mp hx with hx | hx
          · subst x; exact Nat.le_refl _
          · exact Nat.le_trans hde (heSpec.2.2 x hx hax)
        · have hc : e = chosen := by
            simpa [selectConfig, hd, hs, hde] using h
          subst chosen
          refine ⟨List.mem_cons_of_mem d heSpec.1, heSpec.2.1, ?_⟩
          intro x hx hax
          rcases List.mem_cons.mp hx with hx | hx
          · subst x; exact Nat.le_of_lt (Nat.lt_of_not_ge hde)
          · exact heSpec.2.2 x hx hax

/-- Lawfulness follows from soundness. Optimality quantifies only over candidates
accepted by the checker, not over all actually lawful candidates. -/
theorem selected_lawful_and_accepted_optimal {D : Type}
    (accept : D → Bool) (cost : D → Nat) (lawful : D → Prop)
    (ds : List D) (chosen : D)
    (sound : ∀ d ∈ ds, accept d = true → lawful d)
    (selected : selectConfig accept cost ds = some chosen) :
    lawful chosen ∧
      ∀ d ∈ ds, accept d = true → cost chosen ≤ cost d := by
  obtain ⟨hm, ha, hmin⟩ := selectConfig_spec accept cost ds chosen selected
  exact ⟨sound chosen hm ha, hmin⟩

/-! ## A common permitted outcome on each message fibre -/

/-- Worlds may include a policy, authenticated context, and history. A decoder
has access to `key w`, and no additional hidden component of `w`. -/
def SoundDecoder {W K O : Type} (valid : W → Prop) (key : W → K)
    (allow : W → O → Prop) (decode : K → O) : Prop :=
  ∀ w, valid w → allow w (decode (key w))

/-- The intersection is required only on reachable fibres. -/
def CommonFibres {W K O : Type} (valid : W → Prop) (key : W → K)
    (allow : W → O → Prop) : Prop :=
  ∀ k, (∃ w, valid w ∧ key w = k) →
    ∃ o, ∀ w, valid w → key w = k → allow w o

/-- An arbitrary default is used only for unreachable messages. -/
theorem decoder_exists_iff_common_fibres {W K O : Type} [Inhabited O]
    (valid : W → Prop) (key : W → K) (allow : W → O → Prop) :
    (∃ decode, SoundDecoder valid key allow decode) ↔
      CommonFibres valid key allow := by
  classical
  constructor
  · rintro ⟨decode, hd⟩ k _
    refine ⟨decode k, ?_⟩
    intro w hw hk
    simpa [hk] using hd w hw
  · intro common
    let decode : K → O := fun k =>
      if hk : ∃ w, valid w ∧ key w = k then
        Classical.choose (common k hk)
      else default
    refine ⟨decode, ?_⟩
    intro w hw
    have hk : ∃ u, valid u ∧ key u = key w := ⟨w, hw, rfl⟩
    simpa only [decode, dif_pos hk] using
      (Classical.choose_spec (common (key w) hk) w hw rfl)

/-- Side information remains at the decoder: the encoder sends only `message p`.
The key retains authenticated context `x`, and the theorem permits no dependence
of the message on context unavailable to the encoder. -/
theorem policy_decoder_iff {P X M O : Type} [Inhabited O]
    (possible : P → X → Prop) (message : P → M)
    (allow : P → X → O → Prop) :
    (∃ decode : M × X → O,
      SoundDecoder (fun w : P × X => possible w.1 w.2)
        (fun w => (message w.1, w.2))
        (fun w o => allow w.1 w.2 o) decode) ↔
    CommonFibres (fun w : P × X => possible w.1 w.2)
      (fun w => (message w.1, w.2)) (fun w o => allow w.1 w.2 o) :=
  decoder_exists_iff_common_fibres _ _ _

/-- Joint compression must be checked on the combined fibre. -/
theorem joint_decoder_iff {P H M S O : Type} [Inhabited O]
    (possible : P → H → Prop) (message : P → M) (summary : H → S)
    (allow : P → H → O → Prop) :
    (∃ decode : M × S → O,
      SoundDecoder (fun w : P × H => possible w.1 w.2)
        (fun w => (message w.1, summary w.2))
        (fun w o => allow w.1 w.2 o) decode) ↔
    CommonFibres (fun w : P × H => possible w.1 w.2)
      (fun w => (message w.1, summary w.2))
      (fun w o => allow w.1 w.2 o) :=
  decoder_exists_iff_common_fibres _ _ _

/-! ## Preserving all legitimate choices is a stronger requirement -/

def EqualFibres {W K O : Type} (valid : W → Prop) (key : W → K)
    (allow : W → O → Prop) : Prop :=
  ∀ w v, valid w → valid v → key w = key v →
    ∀ o, allow w o ↔ allow v o

def PreservesAllChoices {W K O : Type} (valid : W → Prop) (key : W → K)
    (allow : W → O → Prop) (decode : K → O → Prop) : Prop :=
  ∀ w, valid w → ∀ o, decode (key w) o ↔ allow w o

theorem all_choices_iff_equal_fibres {W K O : Type}
    (valid : W → Prop) (key : W → K) (allow : W → O → Prop) :
    (∃ decode, PreservesAllChoices valid key allow decode) ↔
      EqualFibres valid key allow := by
  constructor
  · rintro ⟨decode, hd⟩ w v hw hv hk o
    have h₁ := hd w hw o
    have h₂ := hd v hv o
    rw [hk] at h₁
    exact h₁.symm.trans h₂
  · intro equal
    refine ⟨fun k o => ∃ w, valid w ∧ key w = k ∧ allow w o, ?_⟩
    intro w hw o
    constructor
    · rintro ⟨v, hv, hk, hao⟩
      exact (equal v w hv hw hk o).mp hao
    · intro hao
      exact ⟨w, hw, rfl, hao⟩

/-- Every pair of these three permitted sets intersects. -/
theorem pairwise_intersection_example :
    ∀ p q : Fin 3, ∃ o : Fin 3, p ≠ o ∧ q ≠ o := by
  intro p q
  by_cases h0 : p ≠ 0 ∧ q ≠ 0
  · exact ⟨0, h0⟩
  by_cases h1 : p ≠ 1 ∧ q ≠ 1
  · exact ⟨1, h1⟩
  refine ⟨2, ?_, ?_⟩ <;> omega

/-- Their total intersection is empty, so pairwise compatibility is insufficient. -/
theorem no_total_intersection_example :
    ¬ ∃ o : Fin 3, ∀ p : Fin 3, p ≠ o := by
  rintro ⟨o, ho⟩
  exact ho o rfl

def choicesExample (p : Bool) (o : Fin 3) : Prop :=
  if p then o = 1 ∨ o = 2 else o = 0 ∨ o = 1

theorem one_common_choice_example :
    SoundDecoder (fun _ : Bool => True) (fun _ => ())
      choicesExample (fun _ => (1 : Fin 3)) := by
  intro p _
  cases p <;> simp [choicesExample]

theorem all_choices_cannot_be_erased_example :
    ¬ ∃ decode : Unit → Fin 3 → Prop,
      PreservesAllChoices (fun _ : Bool => True) (fun _ => ())
        choicesExample decode := by
  intro h
  have equal := (all_choices_iff_equal_fibres
    (fun _ : Bool => True) (fun _ => ()) choicesExample).mp h
  have bad := equal false true trivial trivial rfl (0 : Fin 3)
  simp [choicesExample] at bad

/-! Separately sufficient compressions can rely on each other's discarded data.
Only (false,false) and (true,true) are possible, and the required answer is policy.
-/
theorem history_suffices_with_constant_policy_message :
    SoundDecoder (fun w : Bool × Bool => w.1 = w.2)
      (fun w => w.2) (fun w o => o = w.1) (fun h => h) := by
  intro w hw
  exact hw.symm

theorem policy_suffices_with_constant_history_summary :
    SoundDecoder (fun w : Bool × Bool => w.1 = w.2)
      (fun w => w.1) (fun w o => o = w.1) (fun p => p) := by
  intro _ _
  rfl

theorem joint_constant_compression_fails :
    ¬ ∃ decode : Unit → Bool,
      SoundDecoder (fun w : Bool × Bool => w.1 = w.2)
        (fun _ => ()) (fun w o => o = w.1) decode := by
  rintro ⟨decode, hd⟩
  have hf : decode () = false := hd (false, false) rfl
  have ht : decode () = true := hd (true, true) rfl
  cases hf.symm.trans ht

/-- Unconditionally permitting HOLD makes zero-information choice trivial. A
deadline or completeness requirement must already be encoded in `allow`. -/
theorem universally_allowed_hold_needs_no_information {W K O : Type}
    (valid : W → Prop) (key : W → K) (allow : W → O → Prop) (hold : O)
    (hhold : ∀ w, valid w → allow w hold) :
    SoundDecoder valid key allow (fun _ => hold) := hhold

theorem required_completion_blocks_constant_hold {W K O : Type}
    (valid : W → Prop) (key : W → K) (allow : W → O → Prop) (hold : O)
    (required : ∃ w, valid w ∧ ¬ allow w hold) :
    ¬ SoundDecoder valid key allow (fun _ => hold) := by
  intro hd
  obtain ⟨w, hw, hn⟩ := required
  exact hn (hd w hw)

/-! ## Finite-horizon lawful continuation

The state is observable information, including policy belief, obligations and
deadline data as required by the task. Successor predicates must describe the
exact allowed information-state transitions for necessity as well as sufficiency.
Using an overapproximation yields a conservative sufficient test only. Hidden
states must not be exposed to the plan. Permitted observations and policy queries
are part of the specified action/transition model.
-/

def Viable {S A : Type} (legal : S → A → Prop)
    (next : S → A → S → Prop) (goal : S → Prop) : Nat → S → Prop
  | 0, s => goal s
  | n + 1, s => ∃ a, legal s a ∧ (∃ t, next s a t) ∧
      ∀ t, next s a t → Viable legal next goal n t

/-- A causal finite strategy tree. Its branches depend only on successor
information states; each chosen action is legal and has a possible successor. -/
inductive LawfulPlan {S A : Type} (legal : S → A → Prop)
    (next : S → A → S → Prop) (goal : S → Prop) : Nat → S → Type
  | done {s} : goal s → LawfulPlan legal next goal 0 s
  | step {n s} (a : A) : legal s a → (∃ t, next s a t) →
      (∀ t, next s a t → LawfulPlan legal next goal n t) →
      LawfulPlan legal next goal (n + 1) s

/-- The backward viability test is equivalent to existence of a causal lawful
strategy, including all possible successor branches. -/
theorem viable_iff_lawful_plan {S A : Type} (legal : S → A → Prop)
    (next : S → A → S → Prop) (goal : S → Prop) (n : Nat) (s : S) :
    Viable legal next goal n s ↔ Nonempty (LawfulPlan legal next goal n s) := by
  classical
  induction n generalizing s with
  | zero =>
    constructor
    · intro hg
      exact ⟨LawfulPlan.done hg⟩
    · rintro ⟨plan⟩
      cases plan with
      | done hg => exact hg
  | succ n ih =>
    constructor
    · rintro ⟨a, ha, hn, ht⟩
      exact ⟨LawfulPlan.step a ha hn
        (fun t hnext => Classical.choice ((ih t).mp (ht t hnext)))⟩
    · rintro ⟨plan⟩
      cases plan with
      | step a ha hn ht =>
        exact ⟨a, ha, hn, fun t hnext => (ih t).mpr ⟨ht t hnext⟩⟩

/-- In particular, an action with no possible successor cannot win by vacuity. -/
theorem viability_has_a_real_successor {S A : Type} (legal : S → A → Prop)
    (next : S → A → S → Prop) (goal : S → Prop) (n : Nat) (s : S)
    (hv : Viable legal next goal (n + 1) s) : ∃ a t, next s a t := by
  obtain ⟨a, _, ⟨t, ht⟩, _⟩ := hv
  exact ⟨a, t, ht⟩

/-- To interpret exact-horizon viability as completion by a deadline, completed
states must have an authorized way to preserve the completed requirements. -/
theorem completed_state_can_wait {S A : Type} (legal : S → A → Prop)
    (next : S → A → S → Prop) (goal : S → Prop)
    (keep : ∀ s, goal s → ∃ a, legal s a ∧ next s a s ∧
      ∀ t, next s a t → goal t) (n : Nat) (s : S) (hg : goal s) :
    Viable legal next goal n s := by
  induction n generalizing s with
  | zero => exact hg
  | succ n ih =>
    obtain ⟨a, ha, hs, hpreserve⟩ := keep s hg
    exact ⟨a, ha, ⟨s, hs⟩, fun t ht => ih t (hpreserve t ht)⟩

/-- Repeating HOLD in an unfinished state cannot meet a finite completion goal.
The transition has a successor, so failure is not a dead-end convention. -/
theorem hold_forever_misses_deadline (n : Nat) :
    ¬ Viable (fun _ : Bool => fun _ : Unit => True)
      (fun s _ t => t = s) (fun s => s = true) n false := by
  induction n with
  | zero => simp [Viable]
  | succ n ih =>
    rintro ⟨_, _, _, allNext⟩
    exact ih (allNext false rfl)

end AssuranceEconomics.Interface


-- ============================================================================
-- Bridge
-- ============================================================================


namespace AssuranceEconomics.Observation

/-- Current possible worlds, not a posterior used only for prediction. -/
def Sufficient {W I R A : Type} (possible : W → Prop)
    (probe : I → W → R) (selected : I → Prop) (answer : W → A) : Prop :=
  ∀ x y, possible x → possible y →
    (∀ i, selected i → probe i x = probe i y) → answer x = answer y

/-- Observation sufficiency is exactly coverage of the differently answered
pairs of current possible worlds. Costs are not assumed by this theorem. -/
theorem sufficient_iff_hits {W I R A : Type} (possible : W → Prop)
    (probe : I → W → R) (selected : I → Prop) (answer : W → A) :
    Sufficient possible probe selected answer ↔
      ∀ x y, possible x → possible y → answer x ≠ answer y →
        ∃ i, selected i ∧ probe i x ≠ probe i y := by
  classical
  constructor
  · intro h x y hx hy hn
    apply Classical.byContradiction
    intro hnone
    apply hn
    apply h x y hx hy
    intro i hi
    apply Classical.byContradiction
    intro he
    exact hnone ⟨i, hi, he⟩
  · intro h x y hx hy hs
    apply Classical.byContradiction
    intro hn
    obtain ⟨i, hi, he⟩ := h x y hx hy hn
    exact he (hs i hi)

/-- More certified probes preserve sufficiency; their price may still matter. -/
theorem adding_observations_preserves_sufficiency {W I R A : Type}
    {possible : W → Prop} {probe : I → W → R} {small large : I → Prop}
    {answer : W → A} (hincl : ∀ i, small i → large i)
    (h : Sufficient possible probe small answer) :
    Sufficient possible probe large answer := by
  intro x y hx hy hs
  exact h x y hx hy (fun i hi => hs i (hincl i hi))

/-- An answer constant on current worlds is stable under further restriction.
This statement by itself does not certify that the restricted set is nonempty. -/
theorem restrict_current_worlds {W I R A : Type}
    {old current : W → Prop} {probe : I → W → R} {selected : I → Prop}
    {answer : W → A} (hsub : ∀ w, current w → old w)
    (h : Sufficient old probe selected answer) :
    Sufficient current probe selected answer := by
  intro x y hx hy hs
  exact h x y (hsub x hx) (hsub y hy) hs

end AssuranceEconomics.Observation

namespace AssuranceEconomics.Responsibility

/-! Sources are persistent identifiers, including generation when needed.
A judgment anchor and a duty's source origin have different types. Authentication
and the substantive validity of a discharge record are external predicates.
These definitions model their logical consequences; they do not manufacture
legal authority or cryptographic authenticity. -/

structure Ledger (Source Owner Anchor Origin : Type) where
  anchor : Anchor
  sourceOrigin : Source → Origin
  owner : Source → Owner
  pending : Source → Prop

/-- Review can introduce duties; a recovered PASS never implicitly clears one. -/
def review {S O A G : Type} (l : Ledger S O A G) (newDuty : S → Prop) :
    Ledger S O A G := { l with pending := fun i => l.pending i ∨ newDuty i }

/-- Reassign a holder while retaining the full source-indexed ledger. -/
def transfer {S O A G : Type} (l : Ledger S O A G) (newOwner : S → O) :
    Ledger S O A G := { l with owner := newOwner }

structure Receipt (Source Owner Anchor Origin Record : Type) where
  source : Source
  anchor : Anchor
  sourceOrigin : Origin
  owner : Owner
  record : Record

def ValidClosure {S O A G R : Type} (l : Ledger S O A G)
    (permitted : S → R → Prop) (r : Receipt S O A G R) : Prop :=
  l.pending r.source ∧ r.anchor = l.anchor ∧
    r.sourceOrigin = l.sourceOrigin r.source ∧
    r.owner = l.owner r.source ∧ permitted r.source r.record

/-- The public constructor requires a currently valid source-bound receipt. -/
def closeCertified {S O A G R : Type} (l : Ledger S O A G)
    (permitted : S → R → Prop) (r : Receipt S O A G R)
    (_valid : ValidClosure l permitted r) : Ledger S O A G :=
  { l with pending := fun i => l.pending i ∧ i ≠ r.source }

theorem review_preserves_pending {S O A G : Type} (l : Ledger S O A G)
    (newDuty : S → Prop) (i : S) (h : l.pending i) :
    (review l newDuty).pending i := Or.inl h

theorem transfer_preserves_identity {S O A G : Type} (l : Ledger S O A G)
    (newOwner : S → O) (i : S) :
    (transfer l newOwner).anchor = l.anchor ∧
    (transfer l newOwner).sourceOrigin i = l.sourceOrigin i ∧
    ((transfer l newOwner).pending i ↔ l.pending i) := ⟨rfl, rfl, Iff.rfl⟩

theorem review_then_transfer_preserves_old_duty {S O A G : Type}
    (l : Ledger S O A G) (newDuty : S → Prop) (newOwner : S → O)
    (i : S) (h : l.pending i) :
    (transfer (review l newDuty) newOwner).pending i ∧
      (transfer (review l newDuty) newOwner).sourceOrigin i = l.sourceOrigin i :=
  ⟨Or.inl h, rfl⟩

theorem closure_removes_exact_source {S O A G R : Type} (l : Ledger S O A G)
    (permitted : S → R → Prop) (r : Receipt S O A G R)
    (h : ValidClosure l permitted r) :
    ¬ (closeCertified l permitted r h).pending r.source ∧
      ∀ i, i ≠ r.source →
        ((closeCertified l permitted r h).pending i ↔ l.pending i) := by
  constructor
  · exact fun hp => hp.2 rfl
  · intro i hi
    exact ⟨And.left, fun hp => ⟨hp, hi⟩⟩

theorem removal_requires_valid_record {S O A G R : Type} (l : Ledger S O A G)
    (permitted : S → R → Prop) (r : Receipt S O A G R)
    (h : ValidClosure l permitted r) (i : S)
    (before : l.pending i) (after : ¬ (closeCertified l permitted r h).pending i) :
    i = r.source ∧ permitted i r.record := by
  classical
  have heq : i = r.source := by
    apply Classical.byContradiction
    intro hn
    exact after ⟨before, hn⟩
  refine ⟨heq, ?_⟩
  simpa only [heq] using h.2.2.2.2

theorem wrong_origin_receipt_rejected {S O A G R : Type}
    (l : Ledger S O A G) (permitted : S → R → Prop)
    (r : Receipt S O A G R) (h : r.sourceOrigin ≠ l.sourceOrigin r.source) :
    ¬ ValidClosure l permitted r := fun hv => h hv.2.2.1

theorem wrong_holder_receipt_rejected {S O A G R : Type}
    (l : Ledger S O A G) (permitted : S → R → Prop)
    (r : Receipt S O A G R) (h : r.owner ≠ l.owner r.source) :
    ¬ ValidClosure l permitted r := fun hv => h hv.2.2.2.1

/-- The four gates are separate propositions, not inferred from one another. -/
def Finalized {S O A G : Type} (l : Ledger S O A G)
    (numericPass authorized executed effectConfirmed : Prop) : Prop :=
  numericPass ∧ authorized ∧ executed ∧ effectConfirmed ∧ ∀ i, ¬ l.pending i

theorem unresolved_duty_blocks_finalization {S O A G : Type}
    (l : Ledger S O A G) (pass auth executed effect : Prop)
    (i : S) (hp : l.pending i) : ¬ Finalized l pass auth executed effect := by
  intro h
  exact h.2.2.2.2 i hp

theorem recovery_and_transfer_do_not_finalize {S O A G : Type}
    (l : Ledger S O A G) (newDuty : S → Prop) (newOwner : S → O)
    (i : S) (hp : l.pending i) :
    ¬ Finalized (transfer (review l newDuty) newOwner) True True True True :=
  unresolved_duty_blocks_finalization _ _ _ _ _ i (Or.inl hp)

theorem finalized_has_independent_gates {S O A G : Type}
    (l : Ledger S O A G) (pass auth executed effect : Prop)
    (h : Finalized l pass auth executed effect) :
    auth ∧ executed ∧ effect := ⟨h.2.1, h.2.2.1, h.2.2.2.1⟩

end AssuranceEconomics.Responsibility


-- ============================================================================
-- Economics
-- ============================================================================


/-!
# Exact finite-horizon economics under a cost-aware quotient

This module uses only `Std`.  Transition probabilities are nonnegative integer
weights with a common positive denominator `D`; costs are nonnegative integers
(or a common rescaling of such costs).  `value M H s` is the EXACT numerator of
the expected cost with denominator `D ^ H`.  It does not round expectations.

The contract below assumes equality of aggregate transition mass into each
quotient class, NOT equality of individual transitions or of optimal values.
The weighted-sum theorem derives expectation preservation from that contract.
Bellman induction then proves equality of all finite-horizon optimal values.

The model states must be available information states.  No theorem here grants
access to hidden physical truth.  Legal actions and terminal obligations must
already encode the chosen quality/feasibility contract.  Hard-event semantics,
physical assurance, and the construction of those legal sets are separate
requirements.  This file does not formalize the report's 36-to-6 Python model
or its physical pipeline, and asserts no measured runtime or monetary saving.
-/

namespace AssuranceEconomics.Economics

/-! ## Elementary finite sums and genuine class aggregation -/

def sumOn {X : Type} (xs : List X) (f : X → Nat) : Nat :=
  match xs with
  | [] => 0
  | x :: rest => f x + sumOn rest f

theorem sumOn_congr {X : Type} (xs : List X) (f g : X → Nat)
    (h : ∀ x, x ∈ xs → f x = g x) : sumOn xs f = sumOn xs g := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [sumOn]
    rw [h x (by simp), ih (fun y hy => h y (by simp [hy]))]

theorem sumOn_add {X : Type} (xs : List X) (f g : X → Nat) :
    sumOn xs (fun x => f x + g x) = sumOn xs f + sumOn xs g := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [sumOn, ih]
    omega

theorem sumOn_zero {X : Type} (xs : List X) : sumOn xs (fun _ => 0) = 0 := by
  induction xs with
  | nil => rfl
  | cons x rest ih => simp [sumOn, ih]

theorem sumOn_select {Z : Type} [DecidableEq Z] (zs : List Z)
    (hn : zs.Nodup) (z : Z) (hz : z ∈ zs) (f : Z → Nat) :
    sumOn zs (fun q => if z = q then f q else 0) = f z := by
  induction zs with
  | nil => simp at hz
  | cons q rest ih =>
    have hq := (List.nodup_cons.mp hn).1
    have hr := (List.nodup_cons.mp hn).2
    by_cases he : z = q
    · subst z
      have hzero : sumOn rest (fun r => if q = r then f r else 0) = 0 := by
        calc
          _ = sumOn rest (fun _ => 0) := by
            apply sumOn_congr
            intro r hmem
            have hne : q ≠ r := by
              intro h
              exact hq (h ▸ hmem)
            simp [hne]
          _ = 0 := sumOn_zero rest
      simp [sumOn, hzero]
    · have hzrest : z ∈ rest := by simpa [he] using hz
      simp [sumOn, he, ih hr hzrest]

def weighted {S : Type} (v : S → Nat) : List (Nat × S) → Nat
  | [] => 0
  | (p, s) :: rest => p * v s + weighted v rest

def classMass {S Z : Type} [DecidableEq Z] (phi : S → Z) (z : Z) :
    List (Nat × S) → Nat
  | [] => 0
  | (p, s) :: rest => (if phi s = z then p else 0) + classMass phi z rest

theorem weighted_congr {S : Type} (xs : List (Nat × S))
    (v w : S → Nat) (h : ∀ s, v s = w s) : weighted v xs = weighted w xs := by
  induction xs with
  | nil => rfl
  | cons ps rest ih =>
    rcases ps with ⟨p, s⟩
    simp only [weighted, h s, ih]

/-- A finite weighted expectation is the sum of its class masses times the
class continuation value.  Duplicate raw successors are allowed and add mass. -/
theorem weighted_by_classes {S Z : Type} [DecidableEq Z]
    (phi : S → Z) (zs : List Z) (hn : zs.Nodup)
    (hc : ∀ z, z ∈ zs) (xs : List (Nat × S)) (v : Z → Nat) :
    weighted (fun s => v (phi s)) xs =
      sumOn zs (fun z => classMass phi z xs * v z) := by
  induction xs with
  | nil => simp only [weighted, classMass, Nat.zero_mul]; exact (sumOn_zero zs).symm
  | cons ps rest ih =>
    rcases ps with ⟨p, s⟩
    have hsplit :
        sumOn zs (fun z => classMass phi z ((p, s) :: rest) * v z) =
        sumOn zs (fun z => if phi s = z then p * v z else 0) +
        sumOn zs (fun z => classMass phi z rest * v z) := by
      rw [← sumOn_add]
      apply sumOn_congr
      intro z _
      simp only [classMass, Nat.add_mul]
      by_cases h : phi s = z <;> simp [h]
    rw [hsplit, sumOn_select zs hn (phi s) (hc (phi s)), ← ih]
    rfl

/-- Equal aggregate mass for every class preserves every class-valued
continuation cost.  The two transition lists need not be mapped copies. -/
theorem weighted_lumping {S Z : Type} [DecidableEq Z]
    (phi : S → Z) (zs : List Z) (hn : zs.Nodup) (hc : ∀ z, z ∈ zs)
    (raw : List (Nat × S)) (coarse : List (Nat × Z))
    (hm : ∀ z, classMass phi z raw = classMass id z coarse) (v : Z → Nat) :
    weighted (fun s => v (phi s)) raw = weighted v coarse := by
  rw [weighted_by_classes phi zs hn hc raw v]
  have hg := weighted_by_classes id zs hn hc coarse v
  change weighted v coarse = _ at hg
  rw [hg]
  apply sumOn_congr
  intro z _
  rw [hm z]

/-! ## Finite minima: an actual least attained candidate -/

/-- `0` on the empty list is only a totalization.  Models below require
nonempty legal action lists, and every optimality lemma uses that fact. -/
def minimum : List Nat → Nat
  | [] => 0
  | [x] => x
  | x :: y :: rest => min x (minimum (y :: rest))

theorem minimum_le_of_mem (xs : List Nat) (x : Nat) (hx : x ∈ xs) :
    minimum xs ≤ x := by
  induction xs with
  | nil => simp at hx
  | cons y rest ih =>
    cases rest with
    | nil =>
      have he : x = y := by simpa using hx
      simp [minimum, he]
    | cons z tail =>
      simp only [minimum]
      rcases List.mem_cons.mp hx with h | h
      · subst x; exact Nat.min_le_left _ _
      · exact Nat.le_trans (Nat.min_le_right _ _) (ih h)

theorem minimum_mem (xs : List Nat) (hne : xs ≠ []) : minimum xs ∈ xs := by
  induction xs with
  | nil => exact False.elim (hne rfl)
  | cons x rest ih =>
    cases rest with
    | nil => simp [minimum]
    | cons y tail =>
      have ht : minimum (y :: tail) ∈ y :: tail := ih (by simp)
      by_cases h : x ≤ minimum (y :: tail)
      · simp [minimum, Nat.min_eq_left h]
      · have hl : minimum (y :: tail) ≤ x := by omega
        simp only [minimum, Nat.min_eq_right hl]
        exact List.mem_cons_of_mem x ht

theorem map_congr_on {A B : Type} (as : List A) (f g : A → B)
    (h : ∀ a, a ∈ as → f a = g a) : as.map f = as.map g := by
  induction as with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.map_cons]
    rw [h a (by simp), ih (fun b hb => h b (by simp [hb]))]

theorem finite_minimum_attained {A : Type} (as : List A) (hne : as ≠ [])
    (f : A → Nat) : ∃ a, a ∈ as ∧ f a = minimum (as.map f) := by
  have hmap : as.map f ≠ [] := by
    cases as with
    | nil => exact False.elim (hne rfl)
    | cons a rest => simp
  exact List.mem_map.mp (minimum_mem (as.map f) hmap)

/-! ## Finite stochastic models and the cost-aware quotient contract -/

structure Model (S A O : Type) (D : Nat) where
  states : List S
  states_nodup : states.Nodup
  states_complete : ∀ s, s ∈ states
  denominator_positive : 0 < D
  output : S → O
  actions : S → List A
  actions_nonempty : ∀ s, actions s ≠ []
  cost : S → A → Nat
  terminal : S → Nat
  next : S → A → List (Nat × S)
  normalized : ∀ s a, a ∈ actions s → weighted (fun _ => 1) (next s a) = D

structure CostQuotient {S Z A O : Type} [DecidableEq Z] {D : Nat}
    (raw : Model S A O D) (coarse : Model Z A O D) (phi : S → Z) : Prop where
  onto : ∀ z, ∃ s, phi s = z
  output_eq : ∀ s, raw.output s = coarse.output (phi s)
  actions_eq : ∀ s, raw.actions s = coarse.actions (phi s)
  cost_eq : ∀ s a, a ∈ raw.actions s → raw.cost s a = coarse.cost (phi s) a
  terminal_eq : ∀ s, raw.terminal s = coarse.terminal (phi s)
  lumped_mass : ∀ s a, a ∈ raw.actions s → ∀ z,
    classMass phi z (raw.next s a) = classMass id z (coarse.next (phi s) a)

/-- Exact numerator at denominator `D ^ H`; the one-step immediate cost is
scaled by `D ^ (H+1)` and the weighted continuation is already scaled by `D^H`.
There is no integer division and hence no rounding of expected cost. -/
def value {S A O : Type} {D : Nat} (M : Model S A O D) : Nat → S → Nat
  | 0, s => M.terminal s
  | h + 1, s => minimum ((M.actions s).map (fun a =>
      D ^ (h + 1) * M.cost s a + weighted (value M h) (M.next s a)))

def actionValue {S A O : Type} {D : Nat} (M : Model S A O D)
    (h : Nat) (s : S) (a : A) : Nat :=
  D ^ (h + 1) * M.cost s a + weighted (value M h) (M.next s a)

theorem value_succ {S A O : Type} {D : Nat} (M : Model S A O D)
    (h : Nat) (s : S) :
    value M (h + 1) s = minimum ((M.actions s).map (actionValue M h s)) := rfl

/-- A continuation value that factors through the quotient gives the same
evaluation for every legal action, derived using the class-mass contract. -/
theorem action_value_preserved_of_continuation
    {S Z A O : Type} [DecidableEq Z] {D : Nat}
    {raw : Model S A O D} {coarse : Model Z A O D} {phi : S → Z}
    (q : CostQuotient raw coarse phi) (h : Nat)
    (ih : ∀ s, value raw h s = value coarse h (phi s))
    (s : S) (a : A) (ha : a ∈ raw.actions s) :
    actionValue raw h s a = actionValue coarse h (phi s) a := by
  unfold actionValue
  rw [q.cost_eq s a ha]
  have hv := weighted_congr (raw.next s a) (value raw h)
    (fun t => value coarse h (phi t)) ih
  rw [hv]
  rw [weighted_lumping phi coarse.states coarse.states_nodup coarse.states_complete
    (raw.next s a) (coarse.next (phi s) a) (q.lumped_mass s a ha) (value coarse h)]

/-- Bellman induction: equality for every horizon is a CONCLUSION, not a
contract field.  Costs, all legal actions, terminal costs, and genuinely lumped
transition mass suffice. -/
theorem finite_horizon_value_preserved
    {S Z A O : Type} [DecidableEq Z] {D : Nat}
    {raw : Model S A O D} {coarse : Model Z A O D} {phi : S → Z}
    (q : CostQuotient raw coarse phi) (h : Nat) :
    ∀ s, value raw h s = value coarse h (phi s) := by
  induction h with
  | zero => exact q.terminal_eq
  | succ h ih =>
    intro s
    rw [value_succ, value_succ, ← q.actions_eq s]
    apply congrArg minimum
    apply map_congr_on
    intro a ha
    exact action_value_preserved_of_continuation q h ih s a ha

theorem all_horizon_action_values_preserved
    {S Z A O : Type} [DecidableEq Z] {D : Nat}
    {raw : Model S A O D} {coarse : Model Z A O D} {phi : S → Z}
    (q : CostQuotient raw coarse phi) (h : Nat) (s : S) (a : A)
    (ha : a ∈ raw.actions s) :
    actionValue raw h s a = actionValue coarse h (phi s) a :=
  action_value_preserved_of_continuation q h (finite_horizon_value_preserved q h) s a ha

theorem bellman_minimum_attained {S A O : Type} {D : Nat}
    (M : Model S A O D) (h : Nat) (s : S) :
    ∃ a, a ∈ M.actions s ∧ actionValue M h s a = value M (h + 1) s := by
  rw [value_succ]
  exact finite_minimum_attained (M.actions s) (M.actions_nonempty s) (actionValue M h s)

theorem bellman_value_le_action {S A O : Type} {D : Nat}
    (M : Model S A O D) (h : Nat) (s : S) (a : A) (ha : a ∈ M.actions s) :
    value M (h + 1) s ≤ actionValue M h s a := by
  rw [value_succ]
  exact minimum_le_of_mem _ _ (List.mem_map_of_mem ha)

theorem quotient_minimizer_lifts
    {S Z A O : Type} [DecidableEq Z] {D : Nat}
    {raw : Model S A O D} {coarse : Model Z A O D} {phi : S → Z}
    (q : CostQuotient raw coarse phi) (h : Nat) (s : S) (a : A)
    (ha : a ∈ coarse.actions (phi s))
    (hopt : actionValue coarse h (phi s) a = value coarse (h + 1) (phi s)) :
    a ∈ raw.actions s ∧ actionValue raw h s a = value raw (h + 1) s := by
  have har : a ∈ raw.actions s := by rw [q.actions_eq s]; exact ha
  refine ⟨har, ?_⟩
  rw [all_horizon_action_values_preserved q h s a har, hopt,
      finite_horizon_value_preserved q (h + 1) s]

/-! ## Cost-preserving simulation and a conditional reuse example -/

theorem finite_simulation_nonworsening {P Q : Type}
    (ps : List P) (qs : List Q) (cp : P → Nat) (cq : Q → Nat)
    (hp : ps ≠ [])
    (simulate : ∀ p, p ∈ ps → ∃ q, q ∈ qs ∧ cq q ≤ cp p) :
    minimum (qs.map cq) ≤ minimum (ps.map cp) := by
  obtain ⟨p, hpm, hcost⟩ := finite_minimum_attained ps hp cp
  obtain ⟨q, hqm, hle⟩ := simulate p hpm
  have hmin := minimum_le_of_mem (qs.map cq) (cq q) (List.mem_map_of_mem hqm)
  omega

theorem same_capabilities_same_optimum {P Q : Type}
    (ps : List P) (qs : List Q) (cp : P → Nat) (cq : Q → Nat)
    (hp : ps ≠ []) (hq : qs ≠ [])
    (forward : ∀ p, p ∈ ps → ∃ q, q ∈ qs ∧ cq q ≤ cp p)
    (backward : ∀ q, q ∈ qs → ∃ p, p ∈ ps ∧ cp p ≤ cq q) :
    minimum (ps.map cp) = minimum (qs.map cq) := by
  apply Nat.le_antisymm
  · exact finite_simulation_nonworsening qs ps cq cp hq backward
  · exact finite_simulation_nonworsening ps qs cp cq hp forward

/-- Named synthetic recipes: six lookups and six checks per request, versus
setup 16 and three certified reuse/maintenance operations per request.
This is NOT a measured cost or a uniquely Beacon-specific advantage. -/
def rebuildCost (uses : Nat) : Nat := 12 * uses
def reuseCost (uses : Nat) : Nat := 16 + 3 * uses
def commonCapabilityCost (uses : Nat) : Nat := min (rebuildCost uses) (reuseCost uses)

theorem reuse_strict_break_even (uses : Nat) :
    reuseCost uses < rebuildCost uses ↔ 2 ≤ uses := by
  unfold reuseCost rebuildCost
  omega

theorem rebuild_cheaper_for_one : rebuildCost 1 = 12 ∧ reuseCost 1 = 19 := by decide

theorem common_capability_uses_reuse (uses : Nat) (h : 2 ≤ uses) :
    commonCapabilityCost uses = reuseCost uses := by
  unfold commonCapabilityCost
  apply Nat.min_eq_right
  exact Nat.le_of_lt ((reuse_strict_break_even uses).2 h)

/-! ## A separately declared lifecycle model, checked by kernel reduction

`false` means no certificate survives to the next review; `true` means a long
certificate is available.  At `false`, action `false` buys a one-review proof
for 2 and action `true` buys a proof valid for the declared horizon for 4.
At `true`, the only legal action reuses the proof for zero additional cost.
Every legal action supplies the same current report.  There is no oracle state,
no failed report and no omitted obligation in this small illustrative contract.
This is not the report's probabilistic 36-state evidence model.
-/

def lifecycleModel : Model Bool Bool Unit 1 where
  states := [false, true]
  states_nodup := by decide
  states_complete := by intro s; cases s <;> simp
  denominator_positive := by decide
  output := fun _ => ()
  actions := fun s => if s then [false] else [false, true]
  actions_nonempty := by intro s; cases s <;> simp
  cost := fun s a => if s then 0 else if a then 4 else 2
  terminal := fun _ => 0
  next := fun s a => [(1, s || a)]
  normalized := by intros; simp [weighted]

/-- One-step static acquisition prefers the short proof, whereas three-review
Bellman evaluation prefers the long proof; all numbers follow from the model. -/
theorem lifecycle_static_and_dynamic_choices :
    actionValue lifecycleModel 0 false false = 2 ∧
    actionValue lifecycleModel 0 false true = 4 ∧
    actionValue lifecycleModel 2 false false = 6 ∧
    actionValue lifecycleModel 2 false true = 4 ∧
    value lifecycleModel 3 false = 4 := by decide

end AssuranceEconomics.Economics



-- ============================================================================
-- ObservationExample
-- ============================================================================


/-!
# A kernel-checked seven-world observation economy

Worlds are 000, 001, 010, 011, 100, 101, 110, with coordinates
(baseline, AI, cyber). The required answer is the three truth values
(total = 0, AI = 0, cyber = 0), encoded as the bits 4, 2, 1.
Five deterministic probes reveal baseline, AI, cyber, total, or the whole world,
at prices 2, 2, 2, 3, 6. The prior is uniform on the seven worlds.

This is a fixed-model, one-review example: no expiry, policy change, noisy
observation, or responsibility settlement is included. Both adaptive and static
methods receive the same probes, prices, model, and required answer. The proof
does not compare a privileged method with an unautomated baseline.

A published potential table is merely a candidate certificate. Its local
inequalities are checked by Lean's kernel; a separate structural induction
proves the lower bound for every finite correct adaptive decision tree.
Empty child beliefs are unreachable branches, whose leaf labels are immaterial.
They are not interpreted as a valid PASS judgment about an inconsistent world.
-/

namespace AssuranceEconomics.ObservationExample

abbrev World := Fin 7
abbrev Report := Fin 7
abbrev Probe := Fin 5
abbrev Answer := Fin 8
abbrev Belief := Fin 128
abbrev Selection := Fin 32

def allFin (n : Nat) (p : Fin n → Bool) : Bool := (List.finRange n).all p

theorem allFin_eq_true {n : Nat} (p : Fin n → Bool) :
    allFin n p = true ↔ ∀ i, p i = true := by
  simp [allFin, List.all_eq_true, List.finRange, List.mem_ofFn]

theorem allFin_get {n : Nat} {p : Fin n → Bool}
    (h : allFin n p = true) (i : Fin n) : p i = true :=
  (allFin_eq_true p).mp h i

def sum7 (f : Fin 7 → Nat) : Nat :=
  f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6

def sum5 (f : Fin 5 → Nat) : Nat := f 0 + f 1 + f 2 + f 3 + f 4

theorem sum7_mono (f g : Fin 7 → Nat) (h : ∀ r, f r ≤ g r) :
    sum7 f ≤ sum7 g := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  have h4 := h 4
  have h5 := h 5
  have h6 := h 6
  simp only [sum7]
  omega

theorem sum7_add (f g : Fin 7 → Nat) :
    sum7 (fun r => f r + g r) = sum7 f + sum7 g := by
  simp only [sum7]
  omega

theorem sum7_mul (f : Fin 7 → Nat) (c : Nat) :
    sum7 (fun r => f r * c) = sum7 f * c := by
  simp only [sum7, Nat.add_mul]

theorem sum7_comm (f : Fin 7 → Fin 7 → Nat) :
    sum7 (fun r => sum7 (fun w => f r w)) =
      sum7 (fun w => sum7 (fun r => f r w)) := by
  simp only [sum7]
  omega

theorem sum7_select (r : Fin 7) (f : Fin 7 → Nat) :
    sum7 (fun s => if s = r then f s else 0) = f r := by
  have cases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 := by omega
  rcases cases with h | h | h | h | h | h | h <;> subst r <;> simp [sum7]

def baseline (w : World) : Nat := w.val / 4
def ai (w : World) : Nat := (w.val / 2) % 2
def cyber (w : World) : Nat := w.val % 2
def total (w : World) : Nat := baseline w + ai w + cyber w

def report (i : Probe) (w : World) : Nat :=
  match i.val with
  | 0 => baseline w
  | 1 => ai w
  | 2 => cyber w
  | 3 => total w
  | _ => w.val

def price (i : Probe) : Nat :=
  match i.val with
  | 3 => 3
  | 4 => 6
  | _ => 2

def answer (w : World) : Answer :=
  match w.val with
  | 0 => 7
  | 1 => 2
  | 2 => 1
  | 3 => 0
  | 4 => 3
  | 5 => 2
  | _ => 1

theorem answer_is_required_triple (w : World) :
    (answer w).val = (if total w = 0 then 4 else 0) +
      (if ai w = 0 then 2 else 0) + (if cyber w = 0 then 1 else 0) := by
  have checked : allFin 7 (fun v => decide ((answer v).val =
      (if total v = 0 then 4 else 0) + (if ai v = 0 then 2 else 0) +
        (if cyber v = 0 then 1 else 0))) = true := by decide
  exact of_decide_eq_true (allFin_get checked w)

theorem report_in_range (i : Probe) (w : World) : report i w < 7 := by
  have checked : allFin 5 (fun j => allFin 7
      (fun v => decide (report j v < 7))) = true := by decide
  exact of_decide_eq_true (allFin_get (allFin_get checked i) w)

def observed (i : Probe) (w : World) : Report := ⟨report i w, report_in_range i w⟩

def member (m : Belief) (w : World) : Bool := m.val.testBit w.val

/-- Exact masks of worlds producing each report. -/
def reportMask (i : Probe) (r : Report) : Nat :=
  match i.val, r.val with
  | 0, 0 => 15
  | 0, 1 => 112
  | 1, 0 => 51
  | 1, 1 => 76
  | 2, 0 => 85
  | 2, 1 => 42
  | 3, 0 => 1
  | 3, 1 => 22
  | 3, 2 => 104
  | 4, r => 2 ^ r
  | _, _ => 0

theorem reportMask_correct (i : Probe) (r : Report) (w : World) :
    (reportMask i r).testBit w.val = decide (report i w = r.val) := by
  have checked : allFin 5 (fun j => allFin 7 (fun s => allFin 7
      (fun v => decide ((reportMask j s).testBit v.val =
        decide (report j v = s.val))))) = true := by decide
  exact of_decide_eq_true (allFin_get (allFin_get (allFin_get checked i) r) w)

def child (m : Belief) (i : Probe) (r : Report) : Belief :=
  ⟨m.val &&& reportMask i r, Nat.lt_of_le_of_lt Nat.and_le_left m.isLt⟩

theorem child_is_exact_filter (m : Belief) (i : Probe) (r : Report) (w : World) :
    member (child m i r) w = (member m w && decide (report i w = r.val)) := by
  simp only [member, child, Nat.testBit_and, reportMask_correct]

def count (m : Belief) : Nat := sum7 (fun w => if member m w then 1 else 0)

theorem sum_over_reports (i : Probe) (w : World) (f : Report → Nat) :
    sum7 (fun r => if report i w = r.val then f r else 0) = f (observed i w) := by
  have h := sum7_select (observed i w) f
  simpa only [Fin.ext_iff, observed, eq_comm] using h

theorem branch_mass_identity (m : Belief) (i : Probe) (f : Report → World → Nat) :
    sum7 (fun r => sum7 (fun w => if member (child m i r) w then f r w else 0)) =
      sum7 (fun w => if member m w then f (observed i w) w else 0) := by
  rw [sum7_comm]
  apply congrArg sum7
  funext w
  simp only [child_is_exact_filter]
  cases hm : member m w with
  | false => simp [hm, sum7]
  | true =>
    simp only [hm, Bool.true_and, decide_eq_true_eq, if_true]
    exact sum_over_reports i w (fun r => f r w)

theorem charge_identity (m : Belief) (c : Nat) (f : World → Nat) :
    sum7 (fun w => if member m w then c + f w else 0) =
      count m * c + sum7 (fun w => if member m w then f w else 0) := by
  unfold count
  rw [← sum7_mul, ← sum7_add]
  apply congrArg sum7
  funext w
  cases hm : member m w <;> simp [hm]

def leafCorrect (m : Belief) (a : Answer) : Bool :=
  allFin 7 (fun w => decide (member m w = true → answer w = a))

/-- Independently checkable integer lower-bound certificate, indexed by mask. -/
def potentialTable : List Nat := [
  0, 0, 0, 4, 0, 4, 4, 10, 0, 4, 4, 9, 4, 9, 10, 16,
  0, 4, 4, 10, 4, 10, 10, 18, 4, 9, 10, 16, 10, 16, 16, 24,
  0, 4, 0, 6, 4, 9, 6, 12, 4, 10, 6, 14, 10, 16, 12, 20,
  4, 9, 6, 12, 10, 16, 12, 20, 10, 16, 14, 20, 16, 23, 20, 28,
  0, 4, 4, 9, 0, 6, 6, 12, 4, 10, 10, 16, 6, 14, 12, 20,
  4, 9, 10, 16, 6, 12, 12, 20, 10, 16, 16, 23, 14, 20, 20, 28,
  4, 10, 6, 12, 6, 12, 8, 16, 10, 16, 12, 20, 12, 20, 16, 24,
  10, 16, 12, 19, 12, 19, 16, 24, 16, 23, 20, 27, 20, 27, 24, 32]

def potential (m : Belief) : Nat := potentialTable.getD m.val 0

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem leaf_certificate : allFin 128 (fun m => allFin 8 (fun a =>
    decide (leafCorrect m a = true → potential m = 0))) = true := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem local_bellman_certificate : allFin 128 (fun m => allFin 5 (fun i =>
    decide (potential m ≤ count m * price i +
      sum7 (fun r => potential (child m i r))))) = true := by decide

theorem zero_potential_at_correct_leaf (m : Belief) (a : Answer)
    (h : leafCorrect m a = true) : potential m = 0 :=
  of_decide_eq_true (allFin_get (allFin_get leaf_certificate m) a) h

theorem local_bellman_lower (m : Belief) (i : Probe) :
    potential m ≤ count m * price i + sum7 (fun r => potential (child m i r)) :=
  of_decide_eq_true (allFin_get (allFin_get local_bellman_certificate m) i)

/-! Every finite adaptive tree may choose any probe after any report. Repeating
a probe is allowed; the lower bound does not assume optimal subproblem choices.
-/

inductive Tree where
  | leaf (a : Answer)
  | probe (i : Probe) (branches : Report → Tree)

def correct (m : Belief) : Tree → Bool
  | .leaf a => leafCorrect m a
  | .probe i branches => allFin 7 (fun r => correct (child m i r) (branches r))

/-- Uniform-world cost numerator: a probe charges every world still in its
belief. Children are the exact, disjoint report partitions proved above. -/
def numerator (m : Belief) : Tree → Nat
  | .leaf _ => 0
  | .probe i branches => count m * price i +
      sum7 (fun r => numerator (child m i r) (branches r))

def runTree : Tree → World → Answer
  | .leaf a, _ => a
  | .probe i branches, w => runTree (branches (observed i w)) w

def pathCost : Tree → World → Nat
  | .leaf _, _ => 0
  | .probe i branches, w => price i + pathCost (branches (observed i w)) w

theorem numerator_is_sum_of_world_costs (tree : Tree) (m : Belief) :
    numerator m tree = sum7 (fun w => if member m w then pathCost tree w else 0) := by
  induction tree generalizing m with
  | leaf a => simp [numerator, pathCost, sum7]
  | probe i branches ih =>
    simp only [numerator, pathCost]
    rw [charge_identity]
    apply congrArg (fun n => count m * price i + n)
    calc
      sum7 (fun r => numerator (child m i r) (branches r)) =
          sum7 (fun r => sum7 (fun w => if member (child m i r) w
            then pathCost (branches r) w else 0)) := by
        exact congrArg sum7 (funext (fun r => ih r (child m i r)))
      _ = sum7 (fun w => if member m w
          then pathCost (branches (observed i w)) w else 0) :=
        branch_mass_identity m i (fun r w => pathCost (branches r) w)

theorem correct_tree_returns_required_answer (tree : Tree) (m : Belief)
    (h : correct m tree = true) (w : World) (hw : member m w = true) :
    runTree tree w = answer w := by
  induction tree generalizing m with
  | leaf a =>
    exact (of_decide_eq_true (allFin_get h w) hw).symm
  | probe i branches ih =>
    have hm : member (child m i (observed i w)) w = true := by
      rw [child_is_exact_filter, hw]
      simp [observed]
    exact ih (observed i w) (child m i (observed i w))
      (allFin_get h (observed i w)) hm

theorem required_answers_imply_correct (tree : Tree) (m : Belief)
    (h : ∀ w, member m w = true → runTree tree w = answer w) :
    correct m tree = true := by
  induction tree generalizing m with
  | leaf a =>
    apply (allFin_eq_true _).mpr
    intro w
    apply decide_eq_true
    intro hw
    exact (h w hw).symm
  | probe i branches ih =>
    apply (allFin_eq_true _).mpr
    intro r
    apply ih r (child m i r)
    intro w hw
    rw [child_is_exact_filter] at hw
    have parts : member m w = true ∧ report i w = r.val := by
      simpa only [Bool.and_eq_true, decide_eq_true_eq] using hw
    have ho : observed i w = r := Fin.ext parts.2
    have ans := h w parts.1
    simpa only [runTree, ho] using ans

/-- A genuine all-trees lower bound, independent of the private table generator. -/
theorem every_correct_tree_above_potential (tree : Tree) (m : Belief)
    (h : correct m tree = true) : potential m ≤ numerator m tree := by
  induction tree generalizing m with
  | leaf a =>
    have hz := zero_potential_at_correct_leaf m a h
    simp [numerator, hz]
  | probe i branches ih =>
    have hs : sum7 (fun r => potential (child m i r)) ≤
        sum7 (fun r => numerator (child m i r) (branches r)) :=
      sum7_mono _ _ (fun r => ih r (child m i r) (allFin_get h r))
    exact Nat.le_trans (local_bellman_lower m i)
      (Nat.add_le_add_left hs (count m * price i))

def root : Belief := 127

theorem root_contains_every_world (w : World) : member root w = true := by
  have checked : allFin 7 (fun v => member root v) = true := by decide
  exact allFin_get checked w

theorem root_numerator_is_world_cost_sum (tree : Tree) :
    numerator root tree = sum7 (pathCost tree) := by
  rw [numerator_is_sum_of_world_costs]
  simp only [root_contains_every_world, if_true]

def optimalTree : Tree := .probe 1 (fun a =>
  if a = 0 then .probe 2 (fun c =>
    if c = 0 then .probe 0 (fun b => if b = 0 then .leaf 7 else .leaf 3)
    else .leaf 2)
  else .probe 2 (fun c => if c = 0 then .leaf 1 else .leaf 0))

theorem optimalTree_correct : correct root optimalTree = true := by decide
theorem optimalTree_cost : numerator root optimalTree = 32 := by decide
theorem root_count : count root = 7 := by decide
theorem root_potential : potential root = 32 := by decide

theorem optimalTree_returns_required_answer (w : World) :
    runTree optimalTree w = answer w :=
  correct_tree_returns_required_answer optimalTree root optimalTree_correct w
    (root_contains_every_world w)

theorem adaptive_optimum_32 (tree : Tree) (h : correct root tree = true) :
    32 ≤ numerator root tree := by
  have bound := every_correct_tree_above_potential tree root h
  simpa only [root_potential] using bound

theorem semantic_adaptive_lower_bound (tree : Tree)
    (h : ∀ w, runTree tree w = answer w) : 32 ≤ numerator root tree :=
  adaptive_optimum_32 tree (required_answers_imply_correct tree root (fun w _ => h w))

theorem world_cost_sum_lower_bound (tree : Tree)
    (h : ∀ w, runTree tree w = answer w) : 32 ≤ sum7 (pathCost tree) := by
  have bound := semantic_adaptive_lower_bound tree h
  simpa only [root_numerator_is_world_cost_sum] using bound

/-! ## Nonadaptive acquisition on the same five-probe menu -/

def selected (s : Selection) (i : Probe) : Bool := s.val.testBit i.val
def staticCost (s : Selection) : Nat := sum5 (fun i => if selected s i then price i else 0)
def sameReports (s : Selection) (w v : World) : Bool :=
  allFin 5 (fun i => decide (selected s i = true → report i w = report i v))
def staticSufficient (s : Selection) : Bool :=
  allFin 7 (fun w => allFin 7 (fun v =>
    decide (sameReports s w v = true → answer w = answer v)))

theorem static_sufficiency_meaning (s : Selection) : staticSufficient s = true ↔
    ∀ w v, (∀ i, selected s i = true → report i w = report i v) →
      answer w = answer v := by
  simp only [staticSufficient, sameReports, allFin_eq_true, decide_eq_true_eq]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem static_lower_certificate : allFin 32 (fun s =>
    decide (staticSufficient s = true → 6 ≤ staticCost s)) = true := by decide

theorem every_sufficient_static_selection_costs_six (s : Selection)
    (h : staticSufficient s = true) : 6 ≤ staticCost s :=
  of_decide_eq_true (allFin_get static_lower_certificate s) h

theorem three_bits_are_sufficient : staticSufficient 7 = true := by decide
theorem three_bits_cost_six : staticCost 7 = 6 := by decide
theorem whole_world_is_sufficient : staticSufficient 16 = true := by decide
theorem whole_world_costs_six : staticCost 16 = 6 := by decide

/-- Expected cost is numerator / 7; comparison uses exact integer arithmetic,
without truncating natural-number division. Thus 32/7 < 6 = 42/7. -/
theorem adaptive_strictly_below_static :
    numerator root optimalTree < count root * staticCost 7 := by decide

theorem adaptive_below_every_sufficient_static (s : Selection)
    (h : staticSufficient s = true) :
    numerator root optimalTree < count root * staticCost s := by
  have lower := every_sufficient_static_selection_costs_six s h
  rw [optimalTree_cost, root_count]
  omega

end AssuranceEconomics.ObservationExample


-- ============================================================================
-- Integration
-- ============================================================================

namespace AssuranceEconomics.Integration

/-! A common projection is essential: separate sufficient summaries do not
compose automatically. This theorem combines explicit one-step/output, full
choice and cost contracts for the SAME joint information-state projection.
It does not certify an unmodeled application or the earlier Python experiment.
-/

/-- Arbitrarily long event histories preserve modeled outcomes, every declared
legitimate choice, and the optimal expected cost numerator at every finite horizon. The same
projection is used throughout, and optimal cost equality is derived. -/
theorem joint_future_choices_and_cost
    {S Z Action Output Event Choice : Type} [DecidableEq Z] {D : Nat}
    {raw : Economics.Model S Action Output D}
    {coarse : Economics.Model Z Action Output D} {encode : S → Z}
    (costContract : Economics.CostQuotient raw coarse encode)
    (rawStep : S → Event → S) (summaryStep : Z → Event → Z)
    (updateContract : Complexity.UpdatesExactly rawStep summaryStep encode)
    (allowed : S → Choice → Prop) (summaryAllowed : Z → Choice → Prop)
    (choiceContract : ∀ s o, allowed s o ↔ summaryAllowed (encode s) o)
    (s : S) (events : List Event) (horizon : Nat) :
    raw.output (Complexity.run rawStep s events) =
        coarse.output (Complexity.run summaryStep (encode s) events) ∧
    (∀ o, allowed (Complexity.run rawStep s events) o ↔
        summaryAllowed (Complexity.run summaryStep (encode s) events) o) ∧
    Economics.value raw horizon (Complexity.run rawStep s events) =
        Economics.value coarse horizon (Complexity.run summaryStep (encode s) events) := by
  have commute := Complexity.summary_run_commutes updateContract s events
  constructor
  · exact Complexity.summary_preserves_all_future_outputs updateContract
      costContract.output_eq s events
  constructor
  · intro o
    rw [choiceContract, commute]
  · rw [Economics.finite_horizon_value_preserved costContract, commute]

/-- Whenever the shared output records source-indexed obligations, every future
pending-duty observation is preserved. The source index cannot be silently
replaced with one aggregate boolean. -/
theorem source_indexed_duties_preserved
    {S Z Event Output Source : Type}
    (rawStep : S → Event → S) (summaryStep : Z → Event → Z) (encode : S → Z)
    (rawRead : S → Output) (summaryRead : Z → Output)
    (updateContract : Complexity.UpdatesExactly rawStep summaryStep encode)
    (readContract : Complexity.ReadsExactly rawRead summaryRead encode)
    (pending : Output → Source → Prop) (s : S) (events : List Event) (i : Source) :
    pending (rawRead (Complexity.run rawStep s events)) i ↔
      pending (summaryRead (Complexity.run summaryStep (encode s) events)) i := by
  rw [Complexity.summary_preserves_all_future_outputs updateContract readContract]

end AssuranceEconomics.Integration

-- ============================================================================
-- Assurance asset lifecycle: transport, current validation and charged reuse
-- ============================================================================

namespace AssuranceEconomics.AssetLifecycle

/-! A proof asset is not an authorization or a receipt closing a responsibility.
A proof over an envelope can survive a narrowing even when the numerical
certificate must be instantiated again; a HOLD needs two current witnesses.
This section formalizes a common, explicit four-verdict contract, not a
universal claim of cost reduction. The costs are assigned natural-number units.
-/

inductive Verdict where
  | pass | fail | hold | inconsistent
  deriving DecidableEq

def Meaning {W : Type} (possible goal : W → Prop) : Verdict → Prop
  | .pass => Complexity.EstablishedPass possible goal
  | .fail => Complexity.EstablishedFail possible goal
  | .hold => Complexity.Undetermined possible goal
  | .inconsistent => ¬ Complexity.Consistent possible

/-- The four meanings are pairwise disjoint. This lets a certified result be
compared with any independent certified direct result, rather than merely
asserting its soundness in isolation. -/
theorem meaning_unique {W : Type} {possible goal : W → Prop} {a b : Verdict}
    (ha : Meaning possible goal a) (hb : Meaning possible goal b) : a = b := by
  have passHold : Complexity.EstablishedPass possible goal →
      Complexity.Undetermined possible goal → False := by
    intro hp hh
    obtain ⟨w, hw, hf⟩ := hh.2
    exact hf (hp.2 w hw)
  have failHold : Complexity.EstablishedFail possible goal →
      Complexity.Undetermined possible goal → False := by
    intro hf hh
    obtain ⟨w, hw, hp⟩ := hh.1
    exact hf.2 w hw hp
  have holdConsistent : Complexity.Undetermined possible goal →
      Complexity.Consistent possible := by
    rintro ⟨⟨w, hw, _⟩, _⟩
    exact ⟨w, hw⟩
  cases a <;> cases b <;> try rfl
  all_goals
    exfalso
    simp only [Meaning] at ha hb
    first
    | exact Complexity.pass_and_fail_impossible ha hb
    | exact Complexity.pass_and_fail_impossible hb ha
    | exact passHold ha hb
    | exact passHold hb ha
    | exact failHold ha hb
    | exact failHold hb ha
    | exact ha hb.1
    | exact hb ha.1
    | exact ha (holdConsistent hb)
    | exact hb (holdConsistent ha)

/-- Exact world-image and predicate compatibility. A mere implication or a
common numerical upper bound is not enough to assert equal permission menus. -/
structure ExactPort {W V : Type} (source target : W → Prop)
    (dest destGoal : V → Prop) (map : W → V) : Prop where
  forward : ∀ w, source w → dest (map w)
  cover : ∀ v, dest v → ∃ w, source w ∧ map w = v
  agrees : ∀ w, source w → (target w ↔ destGoal (map w))

theorem transport_meaning {W V : Type}
    {source target : W → Prop} {dest destGoal : V → Prop} {map : W → V}
    (h : ExactPort source target dest destGoal map) (r : Verdict) :
    Meaning source target r ↔ Meaning dest destGoal r := by
  have hc : Complexity.Consistent source ↔ Complexity.Consistent dest := by
    constructor
    · rintro ⟨w, hw⟩
      exact ⟨map w, h.forward w hw⟩
    · rintro ⟨v, hv⟩
      obtain ⟨w, hw, _⟩ := h.cover v hv
      exact ⟨w, hw⟩
  have hp : (∀ w, source w → target w) ↔ (∀ v, dest v → destGoal v) := by
    constructor
    · intro hs v hv
      obtain ⟨w, hw, rfl⟩ := h.cover v hv
      exact (h.agrees w hw).mp (hs w hw)
    · intro hs w hw
      exact (h.agrees w hw).mpr (hs (map w) (h.forward w hw))
  have hf : (∀ w, source w → ¬ target w) ↔ (∀ v, dest v → ¬ destGoal v) := by
    constructor
    · intro hs v hv
      obtain ⟨w, hw, rfl⟩ := h.cover v hv
      exact fun hg => hs w hw ((h.agrees w hw).mpr hg)
    · intro hs w hw hg
      exact hs (map w) (h.forward w hw) ((h.agrees w hw).mp hg)
  have heP : (∃ w, source w ∧ target w) ↔ (∃ v, dest v ∧ destGoal v) := by
    constructor
    · rintro ⟨w, hw, hg⟩
      exact ⟨map w, h.forward w hw, (h.agrees w hw).mp hg⟩
    · rintro ⟨v, hv, hg⟩
      obtain ⟨w, hw, rfl⟩ := h.cover v hv
      exact ⟨w, hw, (h.agrees w hw).mpr hg⟩
  have heF : (∃ w, source w ∧ ¬ target w) ↔ (∃ v, dest v ∧ ¬ destGoal v) := by
    constructor
    · rintro ⟨w, hw, hg⟩
      exact ⟨map w, h.forward w hw, fun ht => hg ((h.agrees w hw).mpr ht)⟩
    · rintro ⟨v, hv, hg⟩
      obtain ⟨w, hw, rfl⟩ := h.cover v hv
      exact ⟨w, hw, fun ht => hg ((h.agrees w hw).mp ht)⟩
  cases r <;> simp only [Meaning, Complexity.EstablishedPass,
    Complexity.EstablishedFail, Complexity.Undetermined, hc, hp, hf, heP, heF]

/-- The same exact world correspondence works for every declared candidate. -/
theorem transport_all_candidates {W V A : Type}
    {source : W → Prop} {dest : V → Prop} {map : W → V}
    (sourceGoal : A → W → Prop) (destGoal : A → V → Prop)
    (h : ∀ a, ExactPort source (sourceGoal a) dest (destGoal a) map) :
    ∀ a r, Meaning source (sourceGoal a) r ↔ Meaning dest (destGoal a) r :=
  fun a r => transport_meaning (h a) r

theorem compose_port {W V U : Type}
    {p g : W → Prop} {q h : V → Prop} {s t : U → Prop}
    {f : W → V} {k : V → U}
    (a : ExactPort p g q h f) (b : ExactPort q h s t k) :
    ExactPort p g s t (fun w => k (f w)) := by
  refine ⟨fun w hw => b.forward _ (a.forward w hw), ?_, ?_⟩
  · intro u hu
    obtain ⟨v, hv, rfl⟩ := b.cover u hu
    obtain ⟨w, hw, rfl⟩ := a.cover v hv
    exact ⟨w, hw, rfl⟩
  · intro w hw
    exact (a.agrees w hw).trans (b.agrees _ (a.forward w hw))

/-- Four forms of reusable evidence. Universal positive/negative proofs use an
envelope; HOLD has two concrete witnesses. An inconsistency proof uses an empty
envelope; it is not a vacuous permit. -/
inductive Asset (W : Type) where
  | pass (envelope : W → Prop)
  | fail (envelope : W → Prop)
  | hold (positive negative : W)
  | inconsistent (envelope : W → Prop)

def Asset.verdict {W : Type} : Asset W → Verdict
  | .pass _ => .pass
  | .fail _ => .fail
  | .hold _ _ => .hold
  | .inconsistent _ => .inconsistent

def Intrinsic {W : Type} (goal : W → Prop) : Asset W → Prop
  | .pass envelope => ∀ w, envelope w → goal w
  | .fail envelope => ∀ w, envelope w → ¬ goal w
  | .hold p n => goal p ∧ ¬ goal n
  | .inconsistent envelope => ¬ Complexity.Consistent envelope

/-- These are CURRENT conditions: a prior approval cannot discharge them.
For the universal verdicts a nonempty current domain is also mandatory. -/
def Applicable {W : Type} (possible : W → Prop) : Asset W → Prop
  | .pass envelope => Complexity.Consistent possible ∧
      ∀ w, possible w → envelope w
  | .fail envelope => Complexity.Consistent possible ∧
      ∀ w, possible w → envelope w
  | .hold p n => possible p ∧ possible n
  | .inconsistent envelope => ∀ w, possible w → envelope w

theorem current_asset_sound {W : Type} {possible goal : W → Prop} (a : Asset W)
    (h : Intrinsic goal a) (v : Applicable possible a) :
    Meaning possible goal a.verdict := by
  cases a with
  | pass envelope =>
    exact ⟨v.1, fun w hw => h w (v.2 w hw)⟩
  | fail envelope =>
    exact ⟨v.1, fun w hw => h w (v.2 w hw)⟩
  | hold p n =>
    exact ⟨⟨p, v.1, h.1⟩, ⟨n, v.2, h.2⟩⟩
  | inconsistent envelope =>
    rintro ⟨w, hw⟩
    exact h ⟨w, v w hw⟩

/-- Narrowing alone does not preserve HOLD or authorize an empty world set.
This guard states the additional witness obligation of the current verdict. -/
def NarrowingGuard {W : Type} (current : W → Prop) : Asset W → Prop
  | .pass _ => Complexity.Consistent current
  | .fail _ => Complexity.Consistent current
  | .hold p n => current p ∧ current n
  | .inconsistent _ => True

theorem narrowing_keeps_old_asset_applicable {W : Type} {old current : W → Prop}
    (a : Asset W) (before : Applicable old a)
    (nested : ∀ w, current w → old w) (guard : NarrowingGuard current a) :
    Applicable current a := by
  cases a with
  | pass envelope => exact ⟨guard, fun w hw => before.2 w (nested w hw)⟩
  | fail envelope => exact ⟨guard, fun w hw => before.2 w (nested w hw)⟩
  | hold p n => exact guard
  | inconsistent envelope => exact fun w hw => before w (nested w hw)

/-- The exact same intrinsic asset supplies a verdict after a certified
narrowing, provided its additional current guard passes. No new proof of the
unchanged goal over the envelope is required by this semantic contract. -/
theorem narrowing_keeps_old_asset_meaning {W : Type} {old current goal : W → Prop}
    (a : Asset W) (proof : Intrinsic goal a) (before : Applicable old a)
    (nested : ∀ w, current w → old w) (guard : NarrowingGuard current a) :
    Meaning current goal a.verdict :=
  current_asset_sound a proof (narrowing_keeps_old_asset_applicable a before nested guard)

/-- Semantic completeness: a correct verdict admits an asset of these forms.
This is existence, not a general efficient proof-search algorithm. -/
theorem correct_verdict_has_asset {W : Type} {possible goal : W → Prop} (r : Verdict)
    (h : Meaning possible goal r) :
    ∃ a : Asset W, a.verdict = r ∧ Intrinsic goal a ∧ Applicable possible a := by
  cases r with
  | pass => exact ⟨.pass possible, rfl, h.2, h.1, fun _ hw => hw⟩
  | fail => exact ⟨.fail possible, rfl, h.2, h.1, fun _ hw => hw⟩
  | hold =>
    obtain ⟨⟨p, hp, gp⟩, ⟨n, hn, gn⟩⟩ := h
    exact ⟨.hold p n, rfl, ⟨gp, gn⟩, hp, hn⟩
  | inconsistent => exact ⟨.inconsistent possible, rfl, h, fun _ hw => hw⟩

theorem transport_current_asset {W V : Type}
    {p g : W → Prop} {q h : V → Prop} {f : W → V}
    (port : ExactPort p g q h f) (a : Asset W)
    (proof : Intrinsic g a) (current : Applicable p a) :
    Meaning q h a.verdict :=
  (transport_meaning port a.verdict).mp (current_asset_sound a proof current)

/-- A failed attempt may be provably invalid or may merely lack a verified
result (timeout, resource limit or abandoned repair). Neither is an approval. -/
inductive AttemptFailure {W : Type} (p g : W → Prop) where
  | invalid (old : Asset W) (proof : ¬ (Intrinsic g old ∧ Applicable p old))
  | unverified

/-- A reuse plan must supply a currently valid asset. The fallback branch
explicitly records a failed attempt and a rebuilt valid asset. The direct
cost is the *assigned* cost of independently qualifying the same request.
A reuse charge includes port/current-context checks, repair attempts and
verification; unsuccessful attempts must pay that charge PLUS direct rebuild.
Tags and assigned costs do not themselves verify historical availability,
actual invocation/proof lineage or causal work saved; those require a log. -/
inductive Plan {W : Type} (possible goal : W → Prop) where
  | direct (asset : Asset W) (intrinsic : Intrinsic goal asset)
      (applicable : Applicable possible asset) (directCost : Nat)
  | reused (asset : Asset W) (intrinsic : Intrinsic goal asset)
      (applicable : Applicable possible asset)
      (directCost check repair verify : Nat)
  | fallback (reason : AttemptFailure possible goal) (asset : Asset W) (intrinsic : Intrinsic goal asset)
      (applicable : Applicable possible asset)
      (directCost check repair verify : Nat)

def Plan.asset {W : Type} {p g : W → Prop} : Plan p g → Asset W
  | .direct a _ _ _ => a
  | .reused a _ _ _ _ _ _ => a
  | .fallback _ a _ _ _ _ _ _ => a

def Plan.bill {W : Type} {p g : W → Prop} : Plan p g → Nat
  | .direct _ _ _ d => d
  | .reused _ _ _ _ c r v => c + r + v
  | .fallback _ _ _ _ d c r v => d + (c + r + v)

def Plan.baseline {W : Type} {p g : W → Prop} : Plan p g → Nat
  | .direct _ _ _ d => d
  | .reused _ _ _ d _ _ _ => d
  | .fallback _ _ _ _ d _ _ _ => d

def Plan.avoidedBuild {W : Type} {p g : W → Prop} : Plan p g → Nat
  | .direct _ _ _ _ => 0
  | .reused _ _ _ d _ _ _ => d
  | .fallback _ _ _ _ _ _ _ _ => 0

def Plan.extraWork {W : Type} {p g : W → Prop} : Plan p g → Nat
  | .direct _ _ _ _ => 0
  | .reused _ _ _ _ c r v => c + r + v
  | .fallback _ _ _ _ _ c r v => c + r + v

theorem plan_sound {W : Type} {p g : W → Prop} (plan : Plan p g) :
    Meaning p g plan.asset.verdict := by
  cases plan with
  | direct a h v _ => exact current_asset_sound a h v
  | reused a h v _ _ _ _ => exact current_asset_sound a h v
  | fallback _ a h v _ _ _ _ => exact current_asset_sound a h v

theorem plan_bill_balance {W : Type} {p g : W → Prop} (plan : Plan p g) :
    plan.bill + plan.avoidedBuild = plan.baseline + plan.extraWork := by
  cases plan <;> simp only [Plan.bill, Plan.avoidedBuild, Plan.baseline, Plan.extraWork] <;> omega

/-- A trace may contain distinct goals, worlds and exact cross-domain
correspondences. A plan always certifies its own current task. -/
structure Stage (W V S O : Type) where
  sourcePossible : W → Prop
  sourceGoal : W → Prop
  destPossible : V → Prop
  destGoal : V → Prop
  map : W → V
  port : ExactPort sourcePossible sourceGoal destPossible destGoal map
  plan : Plan sourcePossible sourceGoal
  newDuty : S → Prop
  nextOwner : S → O
  evidenceCurrent : Prop
  authorized : Prop

/-- External authenticated evidence and current authority are separate gates;
neither is inferred from the mathematical plan or its economic charge. -/
def Stage.eligible {W V S O : Type} (s : Stage W V S O) : Prop :=
  Meaning s.destPossible s.destGoal .pass ∧ s.evidenceCurrent ∧ s.authorized

theorem stage_preserves_verdict {W V S O : Type} (s : Stage W V S O) :
    Meaning s.destPossible s.destGoal s.plan.asset.verdict :=
  (transport_meaning s.port s.plan.asset.verdict).mp (plan_sound s.plan)

/-- Any separately qualified direct result for the current destination
agrees exactly with the selected transported verdict. -/
theorem stage_agrees_with_qualified_direct {W V S O : Type} (s : Stage W V S O)
    (direct : Verdict) (h : Meaning s.destPossible s.destGoal direct) :
    s.plan.asset.verdict = direct :=
  meaning_unique (stage_preserves_verdict s) h

theorem stage_eligibility_exact {W V S O : Type} (s : Stage W V S O) :
    s.eligible ↔ s.plan.asset.verdict = .pass ∧ s.evidenceCurrent ∧ s.authorized := by
  constructor
  · intro h
    exact ⟨stage_agrees_with_qualified_direct s .pass h.1, h.2⟩
  · rintro ⟨hr, he, ha⟩
    have valid := stage_preserves_verdict s
    rw [hr] at valid
    exact ⟨valid, he, ha⟩

/-- A review/transfer phase deliberately has no closure constructor. Discharge
requires the separate currently valid source-bound receipt already formalized
in Responsibility.closeCertified, not an economic or numerical proof. -/
def afterStages {W V S O A G : Type} (l : Responsibility.Ledger S O A G) :
    List (Stage W V S O) → Responsibility.Ledger S O A G
  | [] => l
  | s :: tail =>
      afterStages (Responsibility.transfer (Responsibility.review l s.newDuty) s.nextOwner) tail

theorem trace_preserves_duty_anchor_origin {W V S O A G : Type}
    (l : Responsibility.Ledger S O A G) (stages : List (Stage W V S O)) (i : S) :
    (afterStages l stages).anchor = l.anchor ∧
    (afterStages l stages).sourceOrigin i = l.sourceOrigin i ∧
    (l.pending i → (afterStages l stages).pending i) := by
  induction stages generalizing l with
  | nil => exact ⟨rfl, rfl, id⟩
  | cons s tail ih =>
    have h := ih (Responsibility.transfer (Responsibility.review l s.newDuty) s.nextOwner)
    exact ⟨h.1, h.2.1, fun hp => h.2.2 (Or.inl hp)⟩

theorem new_duty_survives_suffix {W V S O A G : Type}
    (l : Responsibility.Ledger S O A G) (s : Stage W V S O)
    (tail : List (Stage W V S O)) (i : S) (h : s.newDuty i) :
    (afterStages l (s :: tail)).pending i := by
  exact (trace_preserves_duty_anchor_origin
    (Responsibility.transfer (Responsibility.review l s.newDuty) s.nextOwner)
    tail i).2.2 (Or.inr h)

theorem trace_pending_blocks_finalization {W V S O A G : Type}
    (l : Responsibility.Ledger S O A G) (stages : List (Stage W V S O))
    (i : S) (h : l.pending i) (pass auth executed effect : Prop) :
    ¬ Responsibility.Finalized (afterStages l stages) pass auth executed effect :=
  Responsibility.unresolved_duty_blocks_finalization _ _ _ _ _ i
    ((trace_preserves_duty_anchor_origin l stages i).2.2 h)

theorem trace_bill_balance {W V S O : Type}
    (stages : List (Stage W V S O)) :
    Economics.sumOn stages (fun s => s.plan.bill) +
      Economics.sumOn stages (fun s => s.plan.avoidedBuild) =
    Economics.sumOn stages (fun s => s.plan.baseline) +
      Economics.sumOn stages (fun s => s.plan.extraWork) := by
  induction stages with
  | nil => rfl
  | cons s tail ih =>
    simp only [Economics.sumOn]
    have bal := plan_bill_balance s.plan
    omega

/-- Exact break-even including initial extra asset cost, all reuse checks,
repairs and failed attempts: the latter count even when a full rebuild follows.
The reference direct baseline is the sum of assigned same-quality direct costs. -/
theorem trace_strict_savings_iff {W V S O : Type}
    (stages : List (Stage W V S O)) (setup : Nat) :
    setup + Economics.sumOn stages (fun s => s.plan.bill) <
      Economics.sumOn stages (fun s => s.plan.baseline) ↔
    setup + Economics.sumOn stages (fun s => s.plan.extraWork) <
      Economics.sumOn stages (fun s => s.plan.avoidedBuild) := by
  have h := trace_bill_balance stages
  omega

/-- Distinct fixed costs may be included on BOTH sides, e.g. for prospective
customer adoption versus provider development cost, provided the units match. -/
theorem trace_strict_savings_with_both_setups {W V S O : Type}
    (stages : List (Stage W V S O)) (assetSetup directSetup : Nat) :
    assetSetup + Economics.sumOn stages (fun s => s.plan.bill) <
      directSetup + Economics.sumOn stages (fun s => s.plan.baseline) ↔
    assetSetup + Economics.sumOn stages (fun s => s.plan.extraWork) <
      directSetup + Economics.sumOn stages (fun s => s.plan.avoidedBuild) := by
  have h := trace_bill_balance stages
  omega

/-- If a failed attempt takes positive assigned resources, the subsequent full
rebuild is strictly more expensive than immediately rebuilding. -/
theorem fallback_strictly_costs_more {W : Type} {p g : W → Prop}
    (reason : AttemptFailure p g)
    (asset : Asset W) (h : Intrinsic g asset) (v : Applicable p asset)
    (d c r k : Nat) (positive : 0 < c + r + k) :
    d < (Plan.fallback reason asset h v d c r k).bill := by
  simp only [Plan.bill]
  omega

/-- The lifecycle conjunction uses the actual per-stage checked plan and exact
world port; it is not a separate, assumed equality of the output lists.
All verdicts transport, all old source duties persist in the no-closure phase,
and strict economic saving holds exactly at the charged-cost boundary. -/
theorem qualified_lifecycle {W V S O A G : Type}
    (l : Responsibility.Ledger S O A G) (stages : List (Stage W V S O)) (setup : Nat) :
    (∀ s, s ∈ stages → Meaning s.destPossible s.destGoal s.plan.asset.verdict ∧
      (∀ direct, Meaning s.destPossible s.destGoal direct → s.plan.asset.verdict = direct) ∧
      (s.eligible ↔ s.plan.asset.verdict = .pass ∧ s.evidenceCurrent ∧ s.authorized)) ∧
    (∀ i, (afterStages l stages).anchor = l.anchor ∧
      (afterStages l stages).sourceOrigin i = l.sourceOrigin i ∧
      (l.pending i → (afterStages l stages).pending i)) ∧
    (setup + Economics.sumOn stages (fun s => s.plan.bill) <
      Economics.sumOn stages (fun s => s.plan.baseline) ↔
      setup + Economics.sumOn stages (fun s => s.plan.extraWork) <
      Economics.sumOn stages (fun s => s.plan.avoidedBuild)) :=
  ⟨fun s _ => ⟨stage_preserves_verdict s, stage_agrees_with_qualified_direct s, stage_eligibility_exact s⟩,
   fun i => trace_preserves_duty_anchor_origin l stages i,
   trace_strict_savings_iff stages setup⟩

/-- A two-world regression: a proof valid on the old singleton cannot be
reused after the formerly excluded world becomes possible. -/
theorem widened_world_rejects_stale_asset :
    Intrinsic (fun b : Bool => b = false) (.pass (fun b => b = false)) ∧
    Applicable (fun b : Bool => b = false) (.pass (fun b => b = false)) ∧
    ¬ Applicable (fun _ : Bool => True) (.pass (fun b => b = false)) ∧
    Meaning (fun _ : Bool => True) (fun b => b = false) .hold := by
  refine ⟨fun _ hb => hb, ⟨⟨false, rfl⟩, fun _ hb => hb⟩, ?_, ?_⟩
  · intro h
    exact Bool.noConfusion (h.2 true True.intro)
  · exact ⟨⟨false, True.intro, rfl⟩, ⟨true, True.intro, by decide⟩⟩

end AssuranceEconomics.AssetLifecycle

/-! ## Automatic audit of every project declaration in the kernel environment -/

open Lean in
run_cmd do
  let env ← getEnv
  let mut checked := 0
  let mut theorems := 0
  -- Audit logical declarations in the checked kernel environment. Lean's
  -- compiler also installs unsafe erased-code auxiliaries (_cstage/_elambda),
  -- which cannot be used in proofs. Transitive dependencies of EVERY safe
  -- definition and theorem are still checked below, without name exceptions.
  for (name, _) in env.constants.toList do
    if name.toString.startsWith "AssuranceEconomics." then
      match env.checked.get.find? name with
      | none => pure ()
      | some info =>
        unless info.isUnsafe do
          match info with
          | .axiomInfo _ => throwError "Project axiom declaration is forbidden: {name}"
          | .thmInfo _ => theorems := theorems + 1
          | _ => pure ()
          let used ← collectAxioms name
          for ax in used do
            unless ax == ``propext || ax == ``Quot.sound || ax == ``Classical.choice do
              throwError "Unapproved axiom dependency: {name} -> {ax}"
          checked := checked + 1
  logInfo m!"AXIOM AUDIT PASSED: {theorems} theorems; {checked} safe project declarations."
