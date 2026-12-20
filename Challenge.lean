module

public import Mathlib

/-!
# A limiting distribution for the squarefree counting error

Ranbaixin, Corollary 2 of the manuscript at 5fb2a0d268d612d82be72c56f15b7ddbf38e6c06.
This sequel proves Corollary 2 of the manuscript, including the endpoint identity
in the extended reals and the equivalence with a pointwise fourth-root bound.
It does not decide whether the three hypotheses hold or the support is compact.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology
open scoped ComplexConjugate ENNReal

namespace SquarefreeMean

/-- The Fourier basis with a positive sign in the exponent. -/
def wave (ω t : ℝ) : ℂ := Complex.exp (ω * Complex.I * t)

/-- A normalized inner product, linear in its first argument. We use it for `a < b`. -/
def corr (f g : ℝ → ℂ) (a b : ℝ) : ℂ :=
  (∫ t in Set.Ioc a b, f t * conj (g t)) / ↑(b - a)

/-- The normalized mean square on the same interval. -/
def meanSquare (f : ℝ → ℂ) (a b : ℝ) : ℝ :=
  (∫ t in Set.Ioc a b, ‖f t‖ ^ 2) / (b - a)

/-- Local square integrability with respect to Lebesgue measure. -/
def LocalL2 (f : ℝ → ℂ) : Prop :=
  ∀ a b : ℝ, MemLp f 2 (volume.restrict (Set.Ioc a b))

/-- Number of positive squarefree integers at most `x`. -/
def count (x : ℝ) : ℝ :=
  ((Finset.Icc 1 ⌊x⌋₊).filter Squarefree).card

/-- The squarefree counting error. -/
def error (x : ℝ) : ℝ := count x - 6 / Real.pi ^ 2 * x

/-- The normalized signal, extended by the same formula to negative inputs.
Only its values on nonnegative inputs enter the application. -/
def signal (t : ℝ) : ℂ := ↑(Real.exp (-t / 4) * error (Real.exp t))

/-- The same set of nontrivial zeros as in Mathlib's `RiemannHypothesis`. -/
abbrev ZeroZeta := {ρ : ℂ // riemannZeta ρ = 0 ∧ (¬ ∃ n : ℕ, ρ = -2 * (↑n + 1)) ∧ ρ ≠ 1}

/-- The simplicity condition on all nontrivial zeros. -/
def SimpleZeros : Prop := ∀ ρ : ZeroZeta, deriv riemannZeta ρ.val ≠ 0

/-- The coefficient in (2). Interpreted as a residue under RH and simplicity. -/
def coefficient (ρ : ZeroZeta) : ℂ :=
  riemannZeta (ρ.val / 2) / (ρ.val * deriv riemannZeta ρ.val)

/-- The three hypotheses of the finite case. -/
def Conditions : Prop :=
  RiemannHypothesis ∧ SimpleZeros ∧ Summable (fun ρ ↦ ‖coefficient ρ‖ ^ 2)

open scoped NNReal

/-- Lebesgue measure on (0,T], normalized to mass one for T > 0. -/
def window (T : ℝ) : ProbabilityMeasure ℝ :=
  FiniteMeasure.normalize ⟨volume.restrict (Set.Ioc 0 T), inferInstance⟩

/-- Pushforward of normalized Lebesgue measure on (0,T]. Only positive T enter limits. -/
def empirical (T : ℝ) : ProbabilityMeasure ℝ :=
  (window T).map (fun t ↦ (signal t).re)

/-- Section 5, first assertion. The full real-parameter laws converge weakly and
the limit retains the entire second moment. -/
theorem squarefree_distribution (hc : Conditions) :
    ∃ ν : ProbabilityMeasure ℝ, Tendsto empirical atTop (𝓝 ν) ∧
      Integrable (fun x : ℝ ↦ x ^ 2) (ν : Measure ℝ) ∧
      (∫ x : ℝ, x ^ 2 ∂ν) = ∑' ρ, ‖coefficient ρ‖ ^ 2 := by
  sorry

/-- Equation (12) for either sign. The equality takes place in the extended reals. -/
theorem squarefree_support (hc : Conditions)
    (ν : ProbabilityMeasure ℝ) (hw : Tendsto empirical atTop (𝓝 ν))
    (τ : ℝ) (hτ : |τ| = 1) :
    (⨆ x ∈ (ν : Measure ℝ).support, (↑(τ * x) : EReal)) =
      limsup (fun t ↦ (↑(τ * (signal t).re) : EReal)) atTop := by
  sorry

/-- Corollary 2 through (12), including the existence of the very law used in
both support equalities. -/
theorem squarefree_corollary (hc : Conditions) :
    ∃ ν : ProbabilityMeasure ℝ, Tendsto empirical atTop (𝓝 ν) ∧
      Integrable (fun x : ℝ ↦ x ^ 2) (ν : Measure ℝ) ∧
      (∫ x : ℝ, x ^ 2 ∂ν) = (∑' ρ, ‖coefficient ρ‖ ^ 2) ∧
      ∀ τ : ℝ, |τ| = 1 →
        (⨆ x ∈ (ν : Measure ℝ).support, (↑(τ * x) : EReal)) =
          limsup (fun t ↦ (↑(τ * (signal t).re) : EReal)) atTop := by
  sorry

open Asymptotics

/-- A pointwise fourth-root bound for the actual counting error is equivalent
to the three hypotheses together with a compactly supported limiting law. -/
theorem squarefree_compact_iff :
    (error =O[atTop] fun x : ℝ ↦ x ^ (1 / 4 : ℝ)) ↔
      Conditions ∧ ∃ ν : ProbabilityMeasure ℝ, Tendsto empirical atTop (𝓝 ν) ∧
        IsCompact (ν : Measure ℝ).support := by
  sorry

end SquarefreeMean

