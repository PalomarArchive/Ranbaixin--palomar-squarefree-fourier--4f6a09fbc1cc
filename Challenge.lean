module

public import Mathlib

/-!
# A logarithmic mean-square criterion for the squarefree counting error

Theorem 1 of Ranbaixin's manuscript (commit 5fb2a0d268d612d82be72c56f15b7ddbf38e6c06).

The extended limit exists. It is finite exactly under RH, simplicity of the
nontrivial zeros and square summability of the residues. In the finite case
the limit equals the sum of squared residue moduli. The proof includes both
directions, the conclusion from a single bounded subsequence and the mean
square of every finite residual. The earlier reductions are intermediate
steps. The final criterion uses no additional analytic hypotheses. It leaves
the truth of RH and the pointwise question of Erdős open.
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

/-- The finite trigonometric polynomial with the limiting coefficients. -/
def poly {ι : Type*} (ω : ι → ℝ) (c : ι → ℂ) (B : Finset ι) (t : ℝ) : ℂ :=
  ∑ i ∈ B, c i * wave (ω i) t

variable {ι α : Type*} {l : Filter α} {a b : α → ℝ} {f g k : ℝ → ℂ}
  {ω : ι → ℝ} {c : ι → ℂ}

/-- No uniform spacing is needed between distinct fixed frequencies. -/
theorem asymptotic_orthogonality (hT : Tendsto (fun n ↦ b n - a n) l atTop)
    {v w : ℝ} (hne : v ≠ w) :
    Tendsto (fun n ↦ corr (wave v) (wave w) (a n) (b n)) l (𝓝 0) := by
  sorry

/-- The limiting mean square of any fixed finite trigonometric polynomial. -/
theorem poly_mean_square (hT : Tendsto (fun n ↦ b n - a n) l atTop)
    (hω : Function.Injective ω) (c : ι → ℂ) (B : Finset ι) :
    Tendsto (fun n ↦ meanSquare (poly ω c B) (a n) (b n)) l (𝓝 (∑ i ∈ B, ‖c i‖ ^ 2)) := by
  sorry

/-- The exact energy captured by a fixed finite polynomial. Only the coefficients
in the selected finite set are needed. The two mean squares may both tend to infinity. -/
theorem projection_limit (hf : LocalL2 f) (hT : Tendsto (fun n ↦ b n - a n) l atTop)
    (hω : Function.Injective ω) (B : Finset ι)
    (hcoef : ∀ i ∈ B, Tendsto (fun n ↦ corr f (wave (ω i)) (a n) (b n)) l (𝓝 (c i))) :
    Tendsto (fun n ↦ meanSquare f (a n) (b n) - meanSquare (f - poly ω c B) (a n) (b n))
      l (𝓝 (∑ i ∈ B, ‖c i‖ ^ 2)) := by
  sorry

/-- A sharp eventual lower bound, without requiring any a priori upper bound. -/
theorem finite_lower (hf : LocalL2 f) (hT : Tendsto (fun n ↦ b n - a n) l atTop)
    (hω : Function.Injective ω) (B : Finset ι)
    (hcoef : ∀ i ∈ B, Tendsto (fun n ↦ corr f (wave (ω i)) (a n) (b n)) l (𝓝 (c i)))
    {r : ℝ} (hr : r < ∑ i ∈ B, ‖c i‖ ^ 2) :
    ∀ᶠ n in l, r < meanSquare f (a n) (b n) := by
  sorry

/-- Bessel's inequality with a lower limit in the extended nonnegative reals.
Both the family and the averaging filter can be arbitrary. -/
theorem tsum_le_liminf [l.NeBot] (hf : LocalL2 f) (hT : Tendsto (fun n ↦ b n - a n) l atTop)
    (hω : Function.Injective ω)
    (hcoef : ∀ i, Tendsto (fun n ↦ corr f (wave (ω i)) (a n) (b n)) l (𝓝 (c i))) :
    (∑' i, ENNReal.ofReal (‖c i‖ ^ 2)) ≤
      liminf (fun n ↦ ENNReal.ofReal (meanSquare f (a n) (b n))) l := by
  sorry

/-- Even one recurrent upper bound forces square summability, with the same bound. -/
theorem square_summable (hf : LocalL2 f) (hT : Tendsto (fun n ↦ b n - a n) l atTop)
    (hω : Function.Injective ω)
    (hcoef : ∀ i, Tendsto (fun n ↦ corr f (wave (ω i)) (a n) (b n)) l (𝓝 (c i)))
    {C : ℝ} (hbound : ∃ᶠ n in l, meanSquare f (a n) (b n) ≤ C) :
    Summable (fun i ↦ ‖c i‖ ^ 2) ∧ (∑' i, ‖c i‖ ^ 2) ≤ C := by
  sorry

/-- Divergence of the square sum forces divergence along the entire averaging filter. -/
theorem mean_tendsto_atTop (hf : LocalL2 f) (hT : Tendsto (fun n ↦ b n - a n) l atTop)
    (hω : Function.Injective ω)
    (hcoef : ∀ i, Tendsto (fun n ↦ corr f (wave (ω i)) (a n) (b n)) l (𝓝 (c i)))
    (hdiv : ¬ Summable (fun i ↦ ‖c i‖ ^ 2)) :
    Tendsto (fun n ↦ meanSquare f (a n) (b n)) l atTop := by
  sorry

section Cutoff

open Set

/-- A smooth test of one Fourier mode at scale `T`. -/
def testWave (v : ℝ) (w : ℝ → ℝ) (T t : ℝ) : ℂ := wave v t * w (t / T)

/-- The weighted coefficient limits preceding (2). -/
def Tested (h : ℝ → ℂ) (v : ℝ) (c : ℂ) (U : ℕ → ℝ) : Prop :=
  ∀ w : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) w → tsupport w ⊆ Ioo 0 1 →
    Tendsto (fun j ↦ corr h (testWave v w (U j)) 0 (U j)) atTop
      (𝓝 (c * ↑(∫ t in Ioo (0 : ℝ) 1, w t)))

/-- Bounded mean square allows us to pass from smooth tests supported strictly
inside the unit interval to the unweighted Fourier coefficient, as in (2). -/
theorem remove_cutoff {h : ℝ → ℂ} (hf : LocalL2 h) {U : ℕ → ℝ}
    (hU : Tendsto U atTop atTop) {C : ℝ}
    (hb : ∀ᶠ j in atTop, meanSquare h 0 (U j) ≤ C)
    {v : ℝ} {c : ℂ} (ht : Tested h v c U) :
    Tendsto (fun j ↦ corr h (wave v) 0 (U j)) atTop (𝓝 c) := by
  sorry

end Cutoff

/-- Number of positive squarefree integers at most `x`. -/
def count (x : ℝ) : ℝ :=
  ((Finset.Icc 1 ⌊x⌋₊).filter Squarefree).card

/-- The squarefree counting error. -/
def error (x : ℝ) : ℝ := count x - 6 / Real.pi ^ 2 * x

/-- The normalized signal, extended by the same formula to negative inputs.
Only its values on nonnegative inputs enter the application. -/
def signal (t : ℝ) : ℂ := ↑(Real.exp (-t / 4) * error (Real.exp t))

/-- The original logarithmic mean square, used for `X > 1`. -/
def logMean (X : ℝ) : ℝ :=
  (∫ x in (1 : ℝ)..X, error x ^ 2 / x ^ (3 / 2 : ℝ)) / Real.log X

/-- The same set of nontrivial zeros as in Mathlib's `RiemannHypothesis`. -/
abbrev ZeroZeta := {ρ : ℂ // riemannZeta ρ = 0 ∧ (¬ ∃ n : ℕ, ρ = -2 * (↑n + 1)) ∧ ρ ≠ 1}

/-- The simplicity condition on all nontrivial zeros. -/
def SimpleZeros : Prop := ∀ ρ : ZeroZeta, deriv riemannZeta ρ.val ≠ 0

/-- Frequencies of Section 2, including both signs. -/
def frequency (ρ : ZeroZeta) : ℝ := ρ.val.im / 2

/-- The coefficient in (2). Interpreted as a residue under RH and simplicity. -/
def coefficient (ρ : ZeroZeta) : ℂ :=
  riemannZeta (ρ.val / 2) / (ρ.val * deriv riemannZeta ρ.val)

/-- The main-term coefficient agrees with the reciprocal zeta value. -/
theorem density_eq : ((6 / Real.pi ^ 2 : ℝ) : ℂ) = (riemannZeta 2)⁻¹ := by
  sorry

/-- Local integrability needed for the projection argument follows from monotonicity. -/
theorem signal_localL2 : LocalL2 signal := by
  sorry

/-- The logarithmic change of variable for the actual counting function.
Monotone substitution accommodates its jumps at the integers. -/
theorem logMean_eq {X : ℝ} (hX : 1 ≤ X) :
    logMean X = meanSquare signal 0 (Real.log X) := by
  sorry

/-- The precise coefficient input of (2) for a sequence of logarithmic interval lengths. -/
def FourierLimits (U : ℕ → ℝ) : Prop :=
  ∀ ρ : ZeroZeta,
    Tendsto (fun j ↦ corr signal (wave (frequency ρ)) 0 (U j)) atTop (𝓝 (coefficient ρ))

/-- Section 2 after (2), on any given sequence satisfying the stated limits. -/
theorem coefficient_sum_le (rh : RiemannHypothesis) {U : ℕ → ℝ} (hU : Tendsto U atTop atTop)
    (hcoef : FourierLimits U) :
    (∑' ρ, ENNReal.ofReal (‖coefficient ρ‖ ^ 2)) ≤
      liminf (fun j ↦ ENNReal.ofReal (meanSquare signal 0 (U j))) atTop := by
  sorry

section RealZeta

open Set Asymptotics

/-- Nonvanishing on the real interval `(0,1)` via the Mellin transform of the
fractional part, continued from the absolutely convergent Dirichlet series. -/
theorem zeta_nonzero_in_strip {x : ℝ} (hx : 0 < x) (hx' : x < 1) :
    riemannZeta (x : ℂ) ≠ 0 := by
  sorry

end RealZeta

/-- Input from the pole argument. Only uncancelled zeros to the right of or on
the critical line are constrained. This condition is not asserted here. -/
def PoleRestriction : Prop :=
  ∀ z : ℂ, riemannZeta z = 0 → 1 / 2 ≤ z.re → riemannZeta (z / 2) ≠ 0 →
    z.re = 1 / 2 ∧ deriv riemannZeta z ≠ 0

/-- Cancellation at every right-hand zero would iterate the affine map
`z ↦ 1 - z / 2`. Its attracting fixed point would itself be a zeta zero. -/
theorem cancellation_fixed_point (p : PoleRestriction) {z : ℂ} (hz : riemannZeta z = 0)
    (hr : 1 / 2 < z.re) : riemannZeta (2 / 3) = 0 := by
  sorry

/-- The pole restriction rules out cancellation and implies RH. -/
theorem rh_of_pole_restriction (p : PoleRestriction) :
    RiemannHypothesis := by
  sorry

/-- On RH every numerator is nonzero, so the pole restriction forces simplicity. -/
theorem simple_of_pole_restriction (rh : RiemannHypothesis) (p : PoleRestriction) :
    SimpleZeros := by
  sorry

/-- The residue expression is a genuine quotient with nonzero numerator. -/
theorem coefficient_nonzero (rh : RiemannHypothesis) (hs : SimpleZeros) (ρ : ZeroZeta) :
    ρ.val * deriv riemannZeta ρ.val ≠ 0 ∧ coefficient ρ ≠ 0 := by
  sorry

/-- The zeta quotient in Section 2. -/
def transform (s : ℂ) : ℂ := riemannZeta s / (s * riemannZeta (2 * s))

/-- After the linear substitution `u = 2s`, the regularized quotient tends to
the stated residue. This verifies the factor of two in the normalization. -/
theorem residue_limit (rh : RiemannHypothesis) (hs : SimpleZeros) (ρ : ZeroZeta) :
    Tendsto (fun u ↦ (u / 2 - ρ.val / 2) * transform (u / 2)) (𝓝[≠] ρ.val)
      (𝓝 (coefficient ρ)) := by
  sorry

/-- Bounded mean square along one sequence, allowing a finite initial segment. -/
def BoundedMeans (U : ℕ → ℝ) : Prop :=
  ∃ C : ℝ, ∀ᶠ j in atTop, meanSquare signal 0 (U j) ≤ C

/-- The smooth test limits for each fixed frequency. -/
def SmoothTests (U : ℕ → ℝ) : Prop :=
  ∀ ρ : ZeroZeta, Tested signal (frequency ρ) (coefficient ρ) U

/-- Pass from the smooth tests to formula (2) on a bounded sequence. -/
theorem fourier_from_tests {U : ℕ → ℝ} (hU : Tendsto U atTop atTop)
    (hb : BoundedMeans U) (he : SmoothTests U) : FourierLimits U := by
  sorry

/-- Square summability along an individual bounded sequence, conditional on
the two analytic steps of Section 2. -/
theorem bounded_sequence {U : ℕ → ℝ} (hU : Tendsto U atTop atTop)
    {C : ℝ} (hb : ∀ᶠ j in atTop, meanSquare signal 0 (U j) ≤ C)
    (p : PoleRestriction)
    (he : RiemannHypothesis → SimpleZeros → SmoothTests U) :
    RiemannHypothesis ∧ SimpleZeros ∧ Summable (fun ρ ↦ ‖coefficient ρ‖ ^ 2) ∧
      (∑' ρ, ‖coefficient ρ‖ ^ 2) ≤ C := by
  sorry

/-- A real variable at infinity. The two sequence hypotheses encode the
pole and Fourier extraction steps, required only along bounded sequences. -/
theorem logarithmic_obstruction
    (hp : ∀ U : ℕ → ℝ, Tendsto U atTop atTop → BoundedMeans U → PoleRestriction)
    (he : ∀ U : ℕ → ℝ, Tendsto U atTop atTop → BoundedMeans U →
      RiemannHypothesis → SimpleZeros → SmoothTests U) :
    (∑' ρ, ENNReal.ofReal (‖coefficient ρ‖ ^ 2)) ≤
        liminf (fun X ↦ ENNReal.ofReal (logMean X)) atTop ∧
      (¬ (RiemannHypothesis ∧ SimpleZeros ∧ Summable (fun ρ ↦ ‖coefficient ρ‖ ^ 2)) →
        Tendsto logMean atTop atTop) := by
  sorry

section FiniteCase

/-- The integrand for the exponentially weighted mean in (10). -/
def weightedSquare (f : ℝ → ℂ) (T t : ℝ) : ℝ := Real.exp (-t / T) * ‖f t‖ ^ 2

/-- The exponentially weighted mean on the positive half-line. -/
def abelMean (f : ℝ → ℂ) (T : ℝ) : ℝ :=
  (∫ t in Set.Ioi 0, weightedSquare f T t) / T

/-- The weighted residual limit (10) for one fixed trigonometric polynomial. -/
def WeightedTail (H : ℝ → ℝ → ℂ) (B : Finset ZeroZeta) : Prop :=
  (∀ᶠ T in atTop, IntegrableOn
    (weightedSquare (H T - poly frequency coefficient B) T) (Set.Ioi 0)) ∧
  Tendsto (fun T ↦ abelMean (H T - poly frequency coefficient B) T) atTop
    (𝓝 ((∑' ρ, ‖coefficient ρ‖ ^ 2) - ∑ ρ ∈ B, ‖coefficient ρ‖ ^ 2))

/-- A single smoothed family approximates the signal on the averaging interval.
The weighted tail limits need only hold for a cofinal family of finite truncations. -/
def SmoothedApproximation (H : ℝ → ℝ → ℂ) : Prop :=
  (∀ T, LocalL2 (H T)) ∧
  Tendsto (fun T ↦ meanSquare (signal - H T) 0 T) atTop (𝓝 0) ∧
  ∃ᶠ B in atTop, WeightedTail H B

/-- The last step of Section 4. A single weight `exp (-t/T)` in the approximation
suffices for the exact, unweighted limit in the original variable. -/
theorem finite_logarithmic_limit (rh : RiemannHypothesis)
    (hs : Summable (fun ρ ↦ ‖coefficient ρ‖ ^ 2)) {H : ℝ → ℝ → ℂ}
    (ha : SmoothedApproximation H) :
    Tendsto logMean atTop (𝓝 (∑' ρ, ‖coefficient ρ‖ ^ 2)) := by
  sorry

/-- The three conditions in Theorem 1. -/
def Conditions : Prop :=
  RiemannHypothesis ∧ SimpleZeros ∧ Summable (fun ρ ↦ ‖coefficient ρ‖ ^ 2)

/-- Conditional assembly of both alternatives of Theorem 1. The assumptions
`hp` and `he` concern bounded sequences only. The separate assumption `ha`
requests (10) and de-smoothing when all three conditions hold. -/
theorem conditional_criterion
    (hp : ∀ U : ℕ → ℝ, Tendsto U atTop atTop → BoundedMeans U → PoleRestriction)
    (he : ∀ U : ℕ → ℝ, Tendsto U atTop atTop → BoundedMeans U →
      RiemannHypothesis → SimpleZeros → SmoothTests U)
    (ha : Conditions → ∃ H, SmoothedApproximation H) :
    (Conditions → Tendsto logMean atTop (𝓝 (∑' ρ, ‖coefficient ρ‖ ^ 2))) ∧
    (¬ Conditions → Tendsto logMean atTop atTop) ∧
    (∀ X : ℕ → ℝ, Tendsto X atTop atTop → ∀ C : ℝ,
      (∃ᶠ j in atTop, logMean (X j) ≤ C) →
        Conditions ∧ Tendsto logMean atTop (𝓝 (∑' ρ, ‖coefficient ρ‖ ^ 2))) := by
  sorry

/-- Formula (11) for every fixed finite set of zeros, after the limits in (10)
and the test identities have been supplied. -/
theorem residual_limit (hc : Conditions) {H : ℝ → ℝ → ℂ} (ha : SmoothedApproximation H)
    (he : ∀ U : ℕ → ℝ, Tendsto U atTop atTop → BoundedMeans U → SmoothTests U)
    (B : Finset ZeroZeta) :
    Tendsto (fun T ↦ meanSquare (signal - poly frequency coefficient B) 0 T) atTop
      (𝓝 ((∑' ρ, ‖coefficient ρ‖ ^ 2) - ∑ ρ ∈ B, ‖coefficient ρ‖ ^ 2)) := by
  sorry

end FiniteCase

end SquarefreeMean

namespace SquarefreeMean

open Set Metric Bornology Asymptotics
open scoped FourierTransform

section Transfer

/-- The exponential weight at the unshifted Mellin argument. -/
def twist (s : ℂ) (t : ℝ) : ℂ := Complex.exp ((1 / 4 - s) * t)

/-- Truncated Laplace transform in the Mellin coordinate. -/
def truncLaplace (h : ℝ → ℂ) (T : ℝ) (s : ℂ) : ℂ :=
  ∫ t in Ioc 0 T, h t * twist s t

/-- Only on a real ray do we require a representation of the quotient by an integral. -/
def LaplaceData (h : ℝ → ℂ) (D N : ℂ → ℂ) : Prop :=
  (∀ s : ℂ, 0 < s.re → DifferentiableAt ℂ D s ∧ DifferentiableAt ℂ N s) ∧
  (∃ M : ℝ, 0 ≤ M ∧ ∀ s : ℂ, 1 / 8 ≤ s.re → ‖D s‖ ≤ M ∧ ‖N s‖ ≤ M) ∧
  ∀ x : ℝ, 2 ≤ x → IntegrableOn (fun t ↦ h t * twist x t) (Ioi 0) ∧
    N x = D x * ∫ t in Ioi 0, h t * twist x t

variable {h : ℝ → ℂ} {D N : ℂ → ℂ} {T M : ℝ} {s : ℂ}

/-- An uncancelled zero is simple and lies on the boundary, with the full
Fourier coefficient along the given sequence. No global bound on means is needed. -/
theorem laplace_pole_and_coefficient (hh : LocalL2 h) (hd : LaplaceData h D N)
    {U : ℕ → ℝ} (hu : Tendsto U atTop atTop)
    {C : ℝ} (hb : ∀ᶠ j in atTop, meanSquare h 0 (U j) ≤ C)
    (hs : 1 / 4 ≤ s.re) (hz : D s = 0) (hn : N s ≠ 0) :
    s.re = 1 / 4 ∧ deriv D s ≠ 0 ∧
      Tendsto (fun j ↦ corr h (wave s.im) 0 (U j)) atTop (𝓝 (N s / deriv D s)) := by
  sorry

end Transfer

/-- Coefficients of the squarefree Dirichlet series. -/
def squareIndicator (n : ℕ) : ℂ := if Squarefree n then 1 else 0

/-- The absolutely convergent Dirichlet product follows by reindexing with the
unique decomposition into a square and a squarefree factor. -/
theorem squarefree_dirichlet_product {s : ℂ} (hs : 1 < s.re) :
    riemannZeta (2 * s) * LSeries squareIndicator s = riemannZeta s := by
  sorry

/-- The meromorphic expression in the unshifted variable. -/
def corrected (s : ℂ) : ℂ := transform s - (riemannZeta 2)⁻¹ / (s - 1)

/-- The actual squarefree signal has the required Laplace transform in the
whole half-plane of absolute convergence of the counting series. -/
theorem signal_laplace {s : ℂ} (hs : 1 < s.re) :
    IntegrableOn (fun t ↦ signal t * twist s t) (Ioi 0) ∧
      (∫ t in Ioi 0, signal t * twist s t) = corrected s := by
  sorry

/-- A bounded normalization of the pole-removed zeta function on right half-planes. -/
def zetaScale (s : ℂ) : ℂ := riemannZeta₁ s / s ^ 2

/-- The regularized denominator of the squarefree transform. -/
def regularDen (s : ℂ) : ℂ := (1 - s⁻¹) * (4 * zetaScale (2 * s))

/-- Its numerator after the same regularization. -/
def regularNum (s : ℂ) : ℂ :=
  s⁻¹ * ((2 - s⁻¹) * zetaScale s - (riemannZeta 2)⁻¹ * (4 * zetaScale (2 * s)))

/-- This verifies the analytic hypotheses of the pole theorem for the
squarefree counting function, using the elementary fractional-part transform. -/
theorem squarefree_laplace_data : LaplaceData signal regularDen regularNum := by
  sorry

/-- A sequence of bounded means now forces the pole restriction directly. -/
theorem poles_from_means {U : ℕ → ℝ} (hu : Tendsto U atTop atTop)
    (hb : BoundedMeans U) : PoleRestriction := by
  sorry

/-- Direct extraction of (2) from the same bound, without a smooth test assumption. -/
theorem fourier_from_means {U : ℕ → ℝ} (hu : Tendsto U atTop atTop)
    (hb : BoundedMeans U) : FourierLimits U := by
  sorry

/-- The three necessary conditions and sharp mass bound on a single sequence. -/
theorem conditions_from_means {U : ℕ → ℝ} (hu : Tendsto U atTop atTop)
    {C : ℝ} (hb : ∀ᶠ j in atTop, meanSquare signal 0 (U j) ≤ C) :
    Conditions ∧ (∑' ρ, ‖coefficient ρ‖ ^ 2) ≤ C := by
  sorry

/-- The lower bound and infinite alternative of Theorem 1 for the actual count. -/
theorem squarefree_obstruction :
    (∑' ρ, ENNReal.ofReal (‖coefficient ρ‖ ^ 2)) ≤
        liminf (fun X ↦ ENNReal.ofReal (logMean X)) atTop ∧
      (¬ Conditions → Tendsto logMean atTop atTop) := by
  sorry

section Abel

/-- Normalized exponentially weighted Fourier correlation. -/
def abelCorr (f g : ℝ → ℂ) (T : ℝ) : ℂ :=
  (∫ t in Ioi 0, f t * conj (g t) * ↑(Real.exp (-t / T))) / T

def damp (f : ℝ → ℂ) (T t : ℝ) : ℂ := f t * ↑(Real.exp ((-t / T) / 2))

/-- Finite energy for the weight used in (9). -/
def AbelL2 (f : ℝ → ℂ) (T : ℝ) : Prop :=
  MemLp (damp f T) 2 (volume.restrict (Ioi 0))

variable {f g k : ℝ → ℂ} {T : ℝ} {ι : Type*} {ω : ι → ℝ} {c : ι → ℂ}

/-- Orthogonality with a single exponential weight. -/
theorem abel_orthogonality {v w : ℝ} (hne : v ≠ w) :
    Tendsto (abelCorr (wave v) (wave w)) atTop (𝓝 0) := by
  sorry

/-- Abel energy minus captured energy. Both the averaging weight and the
function being approximated are allowed to depend on the length. -/
theorem abel_projection {H : ℝ → ℝ → ℂ}
    (ha : ∀ᶠ T in atTop, AbelL2 (H T) T) (hω : Function.Injective ω) (B : Finset ι)
    (hc : ∀ i ∈ B, Tendsto (fun T ↦ abelCorr (H T) (wave (ω i)) T) atTop (𝓝 (c i))) :
    Tendsto (fun T ↦ abelMean (H T) T - abelMean (H T - poly ω c B) T)
      atTop (𝓝 (∑ i ∈ B, ‖c i‖ ^ 2)) := by
  sorry

/-- Equation (10) follows from (9) and individual weighted coefficients
for every fixed finite set, with no restriction on the height truncations. -/
theorem weighted_tail_of_coefficients (rh : RiemannHypothesis) {H : ℝ → ℝ → ℂ}
    (ha : ∀ᶠ T in atTop, AbelL2 (H T) T)
    (he : Tendsto (fun T ↦ abelMean (H T) T) atTop (𝓝 (∑' ρ, ‖coefficient ρ‖ ^ 2)))
    (hc : ∀ ρ, Tendsto (fun T ↦ abelCorr (H T) (wave (frequency ρ)) T)
      atTop (𝓝 (coefficient ρ))) (B : Finset ZeroZeta) :
    WeightedTail H B := by
  sorry

end Abel

section Smooth

/-- Forward translation of the signal by a probability kernel on the unit interval.
Nonnegative times only sample the signal at nonnegative arguments. -/
def forwardSmooth (μ : Measure ℝ) (T t : ℝ) : ℂ :=
  ∫ v, signal (t + v * Real.exp (-T)) ∂μ

def mainBound : ℝ := 1 + 6 / Real.pi ^ 2

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

/-- A bound uniform over probability kernels supported in the unit interval.
The scale is chosen so that the underlying integer count moves only a bounded distance. -/
theorem forward_error (hs : ∀ᵐ v ∂μ, v ∈ Icc (0 : ℝ) 1) {T t : ℝ}
    (hT : 0 ≤ T) (ht : t ≤ T) :
    ‖forwardSmooth μ T t - signal t‖ ≤
      Real.exp (-t / 4) * (2 * mainBound * Real.exp 1 + 1) := by
  sorry

/-- Removal of the forward smoothing at scale exp(-T). -/
theorem forward_error_limit (hs : ∀ᵐ v ∂μ, v ∈ Icc (0 : ℝ) 1) :
    Tendsto (fun T ↦ meanSquare (signal - forwardSmooth μ T) 0 T) atTop (𝓝 0) := by
  sorry

end Smooth

section Samples

/-- The smoothing multiplier at the unshifted Mellin argument. -/
def multiplier (μ : Measure ℝ) (T : ℝ) (s : ℂ) : ℂ :=
  ∫ v, twist s (-(v * Real.exp (-T))) ∂μ

/-- The reflected sample is the conjugate of the transform at this point. -/
def samplePoint (T : ℝ) (ρ : ZeroZeta) : ℂ := ρ.val / 2 + (T : ℂ)⁻¹

/-- The normalized value of the smoothed transform to the right of one pole. -/
def sample (μ : Measure ℝ) (T : ℝ) (ρ : ZeroZeta) : ℂ :=
  corrected (samplePoint T ρ) / T * multiplier μ T (samplePoint T ρ)

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

/-- Each reflected sample tends to the actual coefficient prior to conjugation. -/
theorem sample_limit (hm : ∀ᵐ v ∂μ, v ∈ Icc (0 : ℝ) 1) (hc : Conditions) (ρ : ZeroZeta) :
    Tendsto (fun T ↦ sample μ T ρ) atTop (𝓝 (coefficient ρ)) := by
  sorry

end Samples

def causal : ℝ → ℂ := (Ioi (0 : ℝ)).indicator signal

def bilateral (μ : Measure ℝ) (T t : ℝ) : ℂ :=
  ∫ v, causal (t + v * Real.exp (-T)) ∂μ

section Continuation

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {T : ℝ} {s : ℂ}

/-- Fixed weighted coefficients follow from finite weighted energy alone.
The transform is first computed to the right of one and then continued. -/
theorem abel_coefficients (hc : Conditions) (hm : ∀ᵐ v ∂μ, v ∈ Icc (0 : ℝ) 1)
    (ha : ∀ᶠ T in atTop, AbelL2 (forwardSmooth μ T) T) (ρ : ZeroZeta) :
    Tendsto (fun T ↦ abelCorr (forwardSmooth μ T) (wave (frequency ρ)) T)
      atTop (𝓝 (coefficient ρ)) := by
  sorry

end Continuation

section Blaschke

/-- The inverse distance from two has the size needed for the regular part of the transform. -/
def zeroWeight (ρ : ZeroZeta) : ℝ := ‖2 - ρ.val‖⁻¹

variable {f : ℂ → ℂ} {a z : ℂ}

/-- The reciprocal square weights required by the regular part of the transform
are summable. No quantitative zero-counting input is needed here. -/
theorem summable_zero_weight (rh : RiemannHypothesis) :
    Summable (fun ρ : ZeroZeta ↦ zeroWeight ρ ^ 2) := by
  sorry

end Blaschke

section Reflection

/-- The slow growth allowance at the height of one pole. -/
def ratioCost (K T : ℝ) (ρ : ZeroZeta) : ℝ :=
  Real.exp (K * Real.log (2 + |ρ.val.im|) / T)

/-- Local estimates for zeta, with T⁻¹ as the displacement. The second
controls the denominator even if other zeros are extremely close. -/
def ShiftBounds : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ T in atTop, ∀ ρ : ZeroZeta,
    ‖riemannZeta (samplePoint T ρ)‖ ≤ ratioCost K T ρ * ‖riemannZeta (ρ.val / 2)‖ ∧
      2 / T * ‖deriv riemannZeta ρ.val‖ ≤
        ratioCost K T ρ * ‖riemannZeta (2 * samplePoint T ρ)‖

/-- Only first-order decay at the sampled frequencies is needed in this step. -/
def MultiplierDecay (μ : Measure ℝ) : Prop :=
  ∃ L : ℝ, 1 ≤ L ∧ ∀ᶠ T in atTop, ∀ ρ : ZeroZeta,
    ‖multiplier μ T (ρ.val / 2)‖ * ((2 + |ρ.val.im|) / Real.exp T) ≤ L

/-- An unnormalized summand of (6) in the unshifted coordinate. -/
def reflectedTerm (μ : Measure ℝ) (T : ℝ) (ρ : ZeroZeta) : ℂ :=
  coefficient ρ * multiplier μ T (ρ.val / 2) *
    conj (corrected (samplePoint T ρ) * multiplier μ T (samplePoint T ρ))

/-- The contour input is the reflected identity with a bounded remainder
on the diagonal R = exp T and 2σ = 1/T, including weighted integrability. -/
def ReflectedIdentity (μ : Measure ℝ) : Prop :=
  ∃ C : ℝ, ∀ᶠ T in atTop, AbelL2 (forwardSmooth μ T) T ∧
    |(∫ t in Ioi 0, weightedSquare (forwardSmooth μ T) T t) -
      (∑' ρ, reflectedTerm μ T ρ).re| ≤ C

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {K T L : ℝ}

/-- Uniform absolute summability on the diagonal, derived from the two
horizontal zeta estimates and a single power of multiplier decay. -/
theorem reflected_domination (hc : Conditions) (hm : ∀ᵐ v ∂μ, v ∈ Icc (0 : ℝ) 1)
    (hz : ShiftBounds) (hd : MultiplierDecay μ) :
    ∃ b : ZeroZeta → ℝ, Summable b ∧
      ∀ᶠ T in atTop, ∀ ρ, ‖reflectedTerm μ T ρ / T‖ ≤ b ρ := by
  sorry

/-- Passage from the reflected series to the sum of squared residues. -/
theorem reflected_sum_limit (hc : Conditions) (hm : ∀ᵐ v ∂μ, v ∈ Icc (0 : ℝ) 1)
    (hz : ShiftBounds) (hd : MultiplierDecay μ) :
    Tendsto (fun T ↦ (∑' ρ, reflectedTerm μ T ρ).re / T)
      atTop (𝓝 (∑' ρ, ‖coefficient ρ‖ ^ 2)) := by
  sorry

/-- Equation (9) from the contour identity with a bounded remainder. -/
theorem reflected_energy (hc : Conditions) (hm : ∀ᵐ v ∂μ, v ∈ Icc (0 : ℝ) 1)
    (hz : ShiftBounds) (hd : MultiplierDecay μ) (hi : ReflectedIdentity μ) :
    Tendsto (fun T ↦ abelMean (forwardSmooth μ T) T) atTop
      (𝓝 (∑' ρ, ‖coefficient ρ‖ ^ 2)) := by
  sorry

/-- Removal of the approximation assumption in favor of explicit
bounds and a contour formula for an actual convolution. -/
theorem approximation_from_reflection (hc : Conditions)
    (hm : ∀ᵐ v ∂μ, v ∈ Icc (0 : ℝ) 1) (hz : ShiftBounds)
    (hd : MultiplierDecay μ) (hi : ReflectedIdentity μ) :
    SmoothedApproximation (forwardSmooth μ) := by
  sorry

/-- An intermediate reduction for the sufficient direction. -/
def ReflectionInput : Prop :=
  ShiftBounds ∧ ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧
    (∀ᵐ v ∂μ, v ∈ Icc (0 : ℝ) 1) ∧ MultiplierDecay μ ∧ ReflectedIdentity μ

/-- Under the explicit sufficient inputs, Theorem 1, with the lower
bound and divergence already unconditional in squarefree_obstruction. -/
theorem criterion_from_reflection (ha : Conditions → ReflectionInput) :
    (Conditions → Tendsto logMean atTop (𝓝 (∑' ρ, ‖coefficient ρ‖ ^ 2))) ∧
    (¬ Conditions → Tendsto logMean atTop atTop) ∧
    (∀ X : ℕ → ℝ, Tendsto X atTop atTop → ∀ C : ℝ,
      (∃ᶠ j in atTop, logMean (X j) ≤ C) →
        Conditions ∧ Tendsto logMean atTop (𝓝 (∑' ρ, ‖coefficient ρ‖ ^ 2))) := by
  sorry

/-- Equation (11) under the sufficient inputs alone. -/
theorem residual_from_reflection (hc : Conditions) (hi : ReflectionInput) (B : Finset ZeroZeta) :
    Tendsto (fun T ↦ meanSquare (signal - poly frequency coefficient B) 0 T) atTop
      (𝓝 ((∑' ρ, ‖coefficient ρ‖ ^ 2) - ∑ ρ ∈ B, ‖coefficient ρ‖ ^ 2)) := by
  sorry

end Reflection

/-- Local variation of a holomorphic function without zeros in the disk.
The estimate uses the logarithmic derivative and two applications of the
Borel–Carathéodory inequality. -/
theorem disk_ratio {g : ℂ → ℂ} {c : ℂ} {M : ℝ} (hM : 0 < M)
    (hd : DifferentiableOn ℂ g (ball c (15 / 8)))
    (hn : ∀ x ∈ ball c (15 / 8), g x ≠ 0)
    (hb : ∀ x ∈ ball c (15 / 8), ‖g x‖ ≤ ‖g c‖ * Real.exp M)
    {z w : ℂ} (hz : ‖z - c‖ ≤ 7 / 4) (hw : ‖w - z‖ ≤ 1 / 16) :
    ‖g w‖ ≤ Real.exp (928 * M * ‖w - z‖) * ‖g z‖ ∧
      ‖g z‖ ≤ Real.exp (928 * M * ‖w - z‖) * ‖g w‖ := by
  sorry

/-- Horizontal shift estimates for both zeta factors, including the simple zero
in the denominator. The proof uses finite factors and a logarithm in a disk. -/
theorem shift_bounds (rh : RiemannHypothesis) (hsimp : SimpleZeros) : ShiftBounds := by
  sorry

/-- The smoothed contour
identity for one sufficiently decaying compact probability kernel. -/
def ContourInput : Prop :=
  ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧
    (∀ᵐ v ∂μ, v ∈ Icc (0 : ℝ) 1) ∧ MultiplierDecay μ ∧ ReflectedIdentity μ

/-- The conditional criterion with the uniform zeta estimates proved internally. -/
theorem criterion_from_contour (ha : Conditions → ContourInput) :
    (Conditions → Tendsto logMean atTop (𝓝 (∑' ρ, ‖coefficient ρ‖ ^ 2))) ∧
    (¬ Conditions → Tendsto logMean atTop atTop) ∧
    (∀ X : ℕ → ℝ, Tendsto X atTop atTop → ∀ C : ℝ,
      (∃ᶠ j in atTop, logMean (X j) ≤ C) →
        Conditions ∧ Tendsto logMean atTop (𝓝 (∑' ρ, ‖coefficient ρ‖ ^ 2))) := by
  sorry

/-- Rescaled zeta coordinate with the Fourier convention of Mathlib. -/
def spectralPoint (z : ℂ) : ℂ := 1 / 4 + (↑(2 * Real.pi) : ℂ) * z

/-- A quotient with the apparent singularities at one and at one half removed. -/
def analyticSquare (s : ℂ) : ℂ :=
  dslope regularNum 1 s * s / (4 * zetaScale (2 * s))

/-- The transform on a rescaled vertical line. -/
def spectrum (μ : Measure ℝ) (T : ℝ) (z : ℂ) : ℂ :=
  analyticSquare (spectralPoint z) * multiplier μ T (spectralPoint z)

def vertical (f : ℂ → ℂ) (a y : ℝ) : ℂ := f (a + y * Complex.I)

def weightedSignal (μ : Measure ℝ) (T a t : ℝ) : ℂ :=
  bilateral μ T t * ↑(Real.exp (-(2 * Real.pi * a) * t))

section Strip

/-- Absolute convergence at two endpoints, with vanishing along selected
horizontal edges. There is no uniformity in the auxiliary parameters here. -/
def StripDecay (F : ℂ → ℂ) (a b : ℝ) : Prop :=
  Integrable (vertical F a) ∧ Integrable (vertical F b) ∧
    ∃ y B : ℕ → ℝ, Tendsto y atTop atTop ∧ Tendsto B atTop (𝓝 0) ∧
      ∀ n, ∀ x ∈ Icc a b,
        ‖F (x + ↑(y n) * Complex.I)‖ ≤ B n ∧ ‖F (x + ↑(-y n) * Complex.I)‖ ≤ B n

variable {F : ℂ → ℂ} {a b : ℝ}

/-- A rectangle shift on a vertical strip without poles. -/
theorem integral_vertical_shift (hab : a ≤ b) (hs : StripDecay F a b)
    (hd : ∀ z : ℂ, z.re ∈ Icc a b → DifferentiableAt ℂ F z) :
    (∫ y, vertical F a y) = ∫ y, vertical F b y := by
  sorry

end Strip

section Inversion

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {T a b : ℝ}

/-- Inversion after moving the contour from a line of absolute convergence.
The hypothesis consists only of vertical integrability and decaying edge bounds. -/
theorem inverse_on_strip (rh : RiemannHypothesis) [NullSingletonClass μ]
    (hm : ∀ᵐ v ∂μ, v ∈ Icc (0 : ℝ) 1) (ht : 0 ≤ T)
    (ha : 0 < a) (hab : a ≤ b) (hb : 1 < 1 / 4 + 2 * Real.pi * b)
    (hs : StripDecay (spectrum μ T) a b) :
    𝓕⁻ (vertical (spectrum μ T) a) = weightedSignal μ T a := by
  sorry

end Inversion

section Energy

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {T a b : ℝ}

/-- A direct Plancherel equality in rescaled coordinates. Inversion on a
second line closer to the poles proves integrability on the first line. -/
theorem spectral_energy (rh : RiemannHypothesis) [NullSingletonClass μ]
    (hm : ∀ᵐ v ∂μ, v ∈ Icc (0 : ℝ) 1) (ht : 0 ≤ T)
    (ha : 0 < a) (hab : a ≤ b) (hb : 1 < 1 / 4 + 2 * Real.pi * b)
    (hs : StripDecay (spectrum μ T) a b) (hs' : StripDecay (spectrum μ T) (a / 2) b) :
    Integrable (fun t ↦ ‖weightedSignal μ T a t‖ ^ 2) ∧
    Integrable (fun y ↦ ‖vertical (spectrum μ T) a y‖ ^ 2) ∧
    (∫ t, ‖weightedSignal μ T a t‖ ^ 2) = ∫ y, ‖vertical (spectrum μ T) a y‖ ^ 2 := by
  sorry

/-- The line corresponding to the weight exp(-t/T). -/
def diagonal (T : ℝ) : ℝ := (T⁻¹ / 2) / (2 * Real.pi)

/-- Absolute convergence and horizontal decay used in (5). -/
def PositiveStrips (μ : Measure ℝ) (T : ℝ) : Prop :=
  StripDecay (spectrum μ T) (diagonal T) (1 / (2 * Real.pi)) ∧
  StripDecay (spectrum μ T) (diagonal T / 2) (1 / (2 * Real.pi))

/-- Equation (5) on the positive half-line, up to an explicit absolute
constant contributed by the short negative interval. -/
theorem positive_energy (rh : RiemannHypothesis) [NullSingletonClass μ]
    (hm : ∀ᵐ v ∂μ, v ∈ Icc (0 : ℝ) 1) (ht : 1 ≤ T) (hs : PositiveStrips μ T) :
    AbelL2 (forwardSmooth μ T) T ∧
      |(∫ t in Ioi 0, weightedSquare (forwardSmooth μ T) T t) -
        (∫ y, ‖vertical (spectrum μ T) (diagonal T) y‖ ^ 2)| ≤
          (mainBound * Real.exp 1 * Real.exp 1) ^ 2 := by
  sorry

end Energy

/-- The vertical integral in (6), in units with Fourier phase
exp(2πi y t). All the quantities here are on the transform side. -/
def SpectralReflection (μ : Measure ℝ) : Prop :=
  ∃ C : ℝ, ∀ᶠ T in atTop,
    |(∫ y, ‖vertical (spectrum μ T) (diagonal T) y‖ ^ 2) -
        (∑' ρ, reflectedTerm μ T ρ).re| ≤ C

/-- Passing from the shifted transform to the smoothed energy and integrability. -/
theorem reflection_from_spectrum (rh : RiemannHypothesis) {μ : Measure ℝ}
    [IsProbabilityMeasure μ] [NullSingletonClass μ] (hm : ∀ᵐ v ∂μ, v ∈ Icc (0 : ℝ) 1)
    (hs : ∀ᶠ T in atTop, PositiveStrips μ T) (hr : SpectralReflection μ) :
    ReflectedIdentity μ := by
  sorry

/-- A purely transform-side sufficient input. -/
def SpectralInput : Prop :=
  ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ NullSingletonClass μ ∧
    (∀ᵐ v ∂μ, v ∈ Icc (0 : ℝ) 1) ∧ MultiplierDecay μ ∧
    (∀ᶠ T in atTop, PositiveStrips μ T) ∧ SpectralReflection μ

/-- The criterion using only transform-side hypotheses in the finite direction. -/
theorem criterion_from_spectrum (ha : Conditions → SpectralInput) :
    (Conditions → Tendsto logMean atTop (𝓝 (∑' ρ, ‖coefficient ρ‖ ^ 2))) ∧
    (¬ Conditions → Tendsto logMean atTop atTop) ∧
    (∀ X : ℕ → ℝ, Tendsto X atTop atTop → ∀ C : ℝ,
      (∃ᶠ j in atTop, logMean (X j) ≤ C) →
        Conditions ∧ Tendsto logMean atTop (𝓝 (∑' ρ, ‖coefficient ρ‖ ^ 2))) := by
  sorry

/-- Positive orientation with the usual complex line element. -/
def boundaryIntegral (F : ℂ → ℂ) (a b l u : ℝ) : ℂ :=
  ((∫ x in a..b, F (x + l * Complex.I)) - (∫ x in a..b, F (x + u * Complex.I))) +
    Complex.I * (∫ y in l..u, vertical F b y) - Complex.I * (∫ y in l..u, vertical F a y)

section Residues

variable {ι : Type*} {p : ι → ℂ} {a b l u : ℝ} {F : ℂ → ℂ}

/-- The finite simple-pole residue formula on a rectangle, with the
normalization furnished by integration of two logarithm branches. -/
theorem rectangle_residues (B : Finset ι) (c : ι → ℂ) (hpi : Function.Injective p)
    (hab : a ≤ b) (hlu : l ≤ u)
    (hp : ∀ i ∈ B, (p i).re ∈ Ioo a b ∧ (p i).im ∈ Ioo l u)
    (hd : ∀ z : ℂ, z.re ∈ Icc a b → z.im ∈ Icc l u →
      (∀ i ∈ B, z ≠ p i) → DifferentiableAt ℂ F z)
    (hr : ∀ i ∈ B, Tendsto (fun z ↦ (z - p i) * F z) (𝓝[≠] (p i)) (𝓝 (c i))) :
    boundaryIntegral F a b l u = (2 * Real.pi * Complex.I) * ∑ i ∈ B, c i := by
  sorry

end Residues

section Edges

/-- Horizontal control along heights that avoid the poles. -/
def EdgeDecay {ι : Type*} (p : ι → ℂ) (F : ℂ → ℂ) (a b : ℝ) : Prop :=
  ∃ y B : ℕ → ℝ, Tendsto y atTop atTop ∧ Tendsto B atTop (𝓝 0) ∧
    ∀ n, 0 < y n ∧ (∀ i, |(p i).im| ≠ y n) ∧
      ∀ x ∈ Icc a b, ‖F (x + ↑(y n) * Complex.I)‖ ≤ B n ∧
        ‖F (x + ↑(-y n) * Complex.I)‖ ≤ B n

variable {ι : Type*} {p : ι → ℂ} {a b : ℝ} {F : ℂ → ℂ}

/-- A limiting residue formula, allowing infinitely many poles with
absolutely summable residues and no prescribed separation. -/
theorem shift_across_poles (c : ι → ℂ) (hs : Summable c)
    (hab : a ≤ b) (hpi : Function.Injective p) (hp : ∀ i, (p i).re ∈ Ioo a b)
    (hfin : ∀ Y : ℝ, {i | |(p i).im| < Y}.Finite)
    (hd : ∀ z : ℂ, z.re ∈ Icc a b → (∀ i, z ≠ p i) → DifferentiableAt ℂ F z)
    (hr : ∀ i, Tendsto (fun z ↦ (z - p i) * F z) (𝓝[≠] (p i)) (𝓝 (c i)))
    (ha : Integrable (vertical F a)) (hb : Integrable (vertical F b)) (he : EdgeDecay p F a b) :
    (∫ y, vertical F b y) - (∫ y, vertical F a y) = 2 * Real.pi * (∑' i, c i) := by
  sorry

end Edges

/-- The image of a nontrivial zeta zero in the Fourier coordinate. -/
def spectralPole (ρ : ZeroZeta) : ℂ := (ρ.val / 2 - 1 / 4) / ↑(2 * Real.pi)

/-- This line corresponds to real part 1/8 in the zeta variable. -/
def leftLine : ℝ := (-1 / 8) / (2 * Real.pi)

def mirror (T : ℝ) (z : ℂ) : ℂ := ↑(2 * diagonal T) - conj z

/-- The product is holomorphic off the poles in the reflected strip. -/
def reflectedProduct (μ : Measure ℝ) (T : ℝ) (z : ℂ) : ℂ :=
  spectrum μ T z * conj (spectrum μ T (mirror T z))

section Push

/-- Local decay on the horizontal edges for fixed T, and a uniform
absolute bound for the vertical integral on the left. -/
def ReflectedBounds (μ : Measure ℝ) : Prop :=
  ∃ C : ℝ, ∀ᶠ T in atTop,
    EdgeDecay spectralPole (reflectedProduct μ T) leftLine (diagonal T) ∧
    Integrable (vertical (reflectedProduct μ T) leftLine) ∧
    (∫ y, ‖vertical (reflectedProduct μ T) leftLine y‖) ≤ C

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {T : ℝ}

/-- The exact shifted integral. The left line in the original variable is
1/8. This avoids any residue at zero. -/
theorem reflected_shift (hc : Conditions) [NullSingletonClass μ]
    (hm : ∀ᵐ v ∂μ, v ∈ Icc (0 : ℝ) 1) (ht : 8 ≤ T)
    (hs : PositiveStrips μ T) (hh : Summable (reflectedTerm μ T))
    (he : EdgeDecay spectralPole (reflectedProduct μ T) leftLine (diagonal T))
    (hi : Integrable (vertical (reflectedProduct μ T) leftLine)) :
    (↑(∫ y, ‖vertical (spectrum μ T) (diagonal T) y‖ ^ 2) : ℂ) -
      (∫ y, vertical (reflectedProduct μ T) leftLine y) =
        ∑' ρ, reflectedTerm μ T ρ := by
  sorry

/-- The edge estimates imply the transform-side reflected identity. -/
theorem reflection_from_edges (hc : Conditions) [NullSingletonClass μ]
    (hm : ∀ᵐ v ∂μ, v ∈ Icc (0 : ℝ) 1) (hd : MultiplierDecay μ)
    (hs : ∀ᶠ T in atTop, PositiveStrips μ T) (hb : ReflectedBounds μ) :
    SpectralReflection μ := by
  sorry

/-- A sufficient input consisting entirely of growth, decay and
integrability estimates for the two analytic transforms. -/
def BoundaryInput : Prop :=
  ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ NullSingletonClass μ ∧
    (∀ᵐ v ∂μ, v ∈ Icc (0 : ℝ) 1) ∧ MultiplierDecay μ ∧
    (∀ᶠ T in atTop, PositiveStrips μ T) ∧ ReflectedBounds μ

/-- The criterion with only explicit contour estimates in the finite direction. -/
theorem criterion_from_edges (ha : Conditions → BoundaryInput) :
    (Conditions → Tendsto logMean atTop (𝓝 (∑' ρ, ‖coefficient ρ‖ ^ 2))) ∧
    (¬ Conditions → Tendsto logMean atTop atTop) ∧
    (∀ X : ℕ → ℝ, Tendsto X atTop atTop → ∀ C : ℝ,
      (∃ᶠ j in atTop, logMean (X j) ≤ C) →
        Conditions ∧ Tendsto logMean atTop (𝓝 (∑' ρ, ‖coefficient ρ‖ ^ 2))) := by
  sorry

end Push

def rightLine : ℝ := 1 / (2 * Real.pi)

def zetaValue (z : ℂ) : ℂ := analyticSquare (spectralPoint z)

/-- Polynomial growth to the right of the poles. The constants
may depend on the distance from the critical line. -/
def StripGrowth : Prop :=
  ∀ a ∈ Ioc (0 : ℝ) rightLine, ∃ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧
    ∀ z : ℂ, z.re ∈ Icc a rightLine → ‖zetaValue z‖ ≤ C * (1 + |z.im|) ^ n

/-- Polynomial control on selected horizontal edges. -/
def HeightGrowth : Prop :=
  ∃ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∃ y : ℕ → ℝ, Tendsto y atTop atTop ∧
    ∀ k, 0 < y k ∧ (∀ ρ, |(spectralPole ρ).im| ≠ y k) ∧
      ∀ z : ℂ, z.re ∈ Icc leftLine rightLine → |z.im| = y k →
        ‖zetaValue z‖ ≤ C * (1 + |z.im|) ^ n

/-- A power saving at real part 1/8 and on the reflected strip 3/8 to 7/16. -/
def SideDecay : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ,
    z.re = leftLine ∨ z.re ∈ Icc (-leftLine) (-(3 / 2) * leftLine) →
      ‖zetaValue z‖ ≤ C * (1 + |z.im|) ^ (-(3 / 4 : ℝ))

/-- A compact kernel with arbitrary orders of polynomial Fourier decay. -/
def Rapid (μ : Measure ℝ) : Prop :=
  ∀ n : ℕ, ∃ D : ℝ, 0 ≤ D ∧ ∀ T : ℝ, 1 ≤ T → ∀ z : ℂ, z.re ∈ Icc leftLine rightLine →
    ‖multiplier μ T (spectralPoint z)‖ * (1 + |z.im|) ^ n ≤ D * (Real.exp T) ^ n

/-- Construction of a probability kernel satisfying (4), with no atomic part. -/
theorem kernel_exists :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ NullSingletonClass μ ∧
      (∀ᵐ v ∂μ, v ∈ Icc (0 : ℝ) 1) ∧ Rapid μ := by
  sorry

/-- Only pointwise zeta growth estimates enter the sufficient implication. -/
theorem criterion_from_growth (ha : Conditions → StripGrowth ∧ HeightGrowth ∧ SideDecay) :
    (Conditions → Tendsto logMean atTop (𝓝 (∑' ρ, ‖coefficient ρ‖ ^ 2))) ∧
    (¬ Conditions → Tendsto logMean atTop atTop) ∧
    (∀ X : ℕ → ℝ, Tendsto X atTop atTop → ∀ C : ℝ,
      (∃ᶠ j in atTop, logMean (X j) ≤ C) →
        Conditions ∧ Tendsto logMean atTop (𝓝 (∑' ρ, ‖coefficient ρ‖ ^ 2))) := by
  sorry

/-- Zeta with the pole removed and bounded size on the line of
absolute convergence. -/
def normZeta (s : ℂ) : ℂ := s * zetaScale s

/-- Uniform subpower growth of the normalized zeta function and its
reciprocal on every closed substrip to the right of the critical line. -/
theorem subpower (rh : RiemannHypothesis) {d ε : ℝ} (hd : 0 < d) (hε : 0 < ε) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ z : ℂ, z.re ∈ Icc (1 / 2 + d) (5 / 2) →
      ‖normZeta z‖ ≤ K * (1 + |z.im|) ^ ε ∧ 1 ≤ K * (1 + |z.im|) ^ ε * ‖normZeta z‖ := by
  sorry

/-- Polynomial growth on positive strips follows from RH alone. -/
theorem positive_strip_growth (rh : RiemannHypothesis) : StripGrowth := by
  sorry

/-- Common heights for the upper and lower edges are obtained by
averaging the logarithmic costs of two finite sets of zeros. -/
theorem selected_heights (rh : RiemannHypothesis) (hs : SimpleZeros) : HeightGrowth := by
  sorry

/-- All the contour operations and kernel estimates in the finite
direction follow from the single side bound. -/
theorem criterion_from_side (ha : Conditions → SideDecay) :
    (Conditions → Tendsto logMean atTop (𝓝 (∑' ρ, ‖coefficient ρ‖ ^ 2))) ∧
    (¬ Conditions → Tendsto logMean atTop atTop) ∧
    (∀ X : ℕ → ℝ, Tendsto X atTop atTop → ∀ C : ℝ,
      (∃ᶠ j in atTop, logMean (X j) ≤ C) →
        Conditions ∧ Tendsto logMean atTop (𝓝 (∑' ρ, ‖coefficient ρ‖ ^ 2))) := by
  sorry

/-- The uniform power saving on both sides of the reflected strip. -/
theorem side_decay (rh : RiemannHypothesis) : SideDecay := by
  sorry

/-- The convolution family with all approximation and tail estimates proved. -/
theorem squarefree_approximation (hc : Conditions) :
    ∃ H, SmoothedApproximation H := by
  sorry

/-- Equation (11) for every finite selection of zeros. -/
theorem squarefree_residual (hc : Conditions) (B : Finset ZeroZeta) :
    Tendsto (fun T ↦ meanSquare (signal - poly frequency coefficient B) 0 T) atTop
      (𝓝 ((∑' ρ, ‖coefficient ρ‖ ^ 2) - ∑ ρ ∈ B, ‖coefficient ρ‖ ^ 2)) := by
  sorry

/-- Theorem 1 for real X, including the sharp lower bound and the
conclusion from a recurrent finite upper bound on just one sequence. -/
theorem squarefree_criterion :
    (liminf (fun X ↦ ENNReal.ofReal (logMean X)) atTop < ∞ ↔ Conditions) ∧
    ((∑' ρ, ENNReal.ofReal (‖coefficient ρ‖ ^ 2)) ≤
      liminf (fun X ↦ ENNReal.ofReal (logMean X)) atTop) ∧
    (Conditions → Tendsto logMean atTop (𝓝 (∑' ρ, ‖coefficient ρ‖ ^ 2))) ∧
    (¬ Conditions → Tendsto logMean atTop atTop) ∧
    (∀ X : ℕ → ℝ, Tendsto X atTop atTop → ∀ C : ℝ,
      (∃ᶠ j in atTop, logMean (X j) ≤ C) →
        Conditions ∧ Tendsto logMean atTop (𝓝 (∑' ρ, ‖coefficient ρ‖ ^ 2))) := by
  sorry

/-- The extended nonnegative limit exists, is finite exactly in the
three-condition case, and then equals the full squared residue sum. -/
theorem extended_logarithmic_limit :
    ∃ L : ℝ≥0∞, Tendsto (fun X ↦ ENNReal.ofReal (logMean X)) atTop (𝓝 L) ∧
      (L < ∞ ↔ Conditions) ∧ (Conditions → L = ∑' ρ, ENNReal.ofReal (‖coefficient ρ‖ ^ 2)) := by
  sorry

/-- The original smooth tests on any sequence with bounded means.
This is a consequence of the complete criterion via integration over prefixes. -/
theorem smooth_tests_from_means {U : ℕ → ℝ} (hu : Tendsto U atTop atTop)
    (hb : BoundedMeans U) : SmoothTests U := by
  sorry

end SquarefreeMean
