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

private lemma norm_wave (w t : ℝ) : ‖wave w t‖ = 1 := by
  simp [wave, Complex.norm_exp]

private lemma wave_L2 (w : ℝ) : LocalL2 (wave w) :=
  fun _ _ ↦ MemLp.of_bound (by unfold wave; fun_prop) 1
    (Eventually.of_forall fun t ↦ (norm_wave w t).le)

private lemma poly_L2 (w : ι → ℝ) (d : ι → ℂ) (B : Finset ι) : LocalL2 (poly w d B) :=
  fun x y ↦ memLp_finsetSum B (fun i _ ↦ (wave_L2 (w i) x y).const_mul (d i))

private lemma corr_self (h : ℝ → ℂ) (x y : ℝ) : corr h h x y = ↑(meanSquare h x y) := by
  simp only [corr, Complex.mul_conj, Complex.normSq_eq_norm_sq, integral_complex_ofReal,
    meanSquare, Complex.ofReal_div]

private lemma conj_corr (h p : ℝ → ℂ) (x y : ℝ) :
    conj (corr h p x y) = corr p h x y := by
  simp only [corr, map_div₀, Complex.conj_ofReal, ← integral_conj, map_mul, starRingEnd_self_apply,
    mul_comm]

private lemma integrable_corr (hf : LocalL2 f) (hk : LocalL2 k) (x y : ℝ) :
    Integrable (fun t ↦ f t * conj (k t)) (volume.restrict (Set.Ioc x y)) :=
  (hf x y).integrable_mul (hk x y).star

private lemma corr_sub (hf : LocalL2 f) (hg : LocalL2 g) (hk : LocalL2 k) (x y : ℝ) :
    corr (f - g) k x y = corr f k x y - corr g k x y := by
  simp only [corr, Pi.sub_apply, sub_mul,
    integral_sub (integrable_corr hf hk x y) (integrable_corr hg hk x y), sub_div]

private lemma corr_sub_right (hf : LocalL2 f) (hg : LocalL2 g) (hk : LocalL2 k) (x y : ℝ) :
    corr k (f - g) x y = corr k f x y - corr k g x y := by
  rw [← conj_corr, corr_sub hf hg hk, map_sub, conj_corr, conj_corr]

private lemma captured (hf : LocalL2 f) (hg : LocalL2 g) (x y : ℝ) :
    ↑(meanSquare f x y - meanSquare (f - g) x y) =
      corr g f x y + conj (corr g f x y) - corr g g x y := by
  rw [Complex.ofReal_sub, ← corr_self, ← corr_self, corr_sub hf hg
    (fun r s ↦ (hf r s).sub (hg r s)), corr_sub_right hf hg hf, corr_sub_right hf hg hg,
    conj_corr]
  ring

private lemma corr_poly (hf : LocalL2 f) (w : ι → ℝ) (d : ι → ℂ) (B : Finset ι) (x y : ℝ) :
    corr (poly w d B) f x y = ∑ i ∈ B, d i * corr (wave (w i)) f x y := by
  simp only [corr, poly, Finset.sum_mul, mul_assoc,
    integral_finsetSum B (fun i _ ↦ (integrable_corr (wave_L2 (w i)) hf x y).const_mul (d i)),
    integral_const_mul, Finset.sum_div, mul_div_assoc]

private lemma wave_sub (v w t : ℝ) :
    wave v t * conj (wave w t) = wave (v - w) t := by
  simp only [wave, ← Complex.exp_conj, ← Complex.exp_add, map_mul, Complex.conj_ofReal,
    Complex.conj_I, Complex.ofReal_add, Complex.ofReal_neg, add_mul, mul_neg, neg_mul,
    sub_eq_add_neg]

private lemma corr_wave_self (w : ℝ) {x y : ℝ} (h : x < y) :
    corr (wave w) (wave w) x y = 1 := by
  simp only [corr_self, meanSquare, norm_wave, one_pow, setIntegral_const, smul_eq_mul,
    Real.volume_real_Ioc_of_le h.le, mul_one, div_self (sub_ne_zero.mpr h.ne'), Complex.ofReal_one]

private lemma wave_integral_bound (x y w : ℝ) (hxy : x ≤ y) (hw : w ≠ 0) :
    ‖∫ t in Set.Ioc x y, wave w t‖ ≤ 2 / ‖(w : ℂ) * Complex.I‖ := by
  unfold wave
  rw [← intervalIntegral.integral_of_le hxy,
    integral_exp_mul_complex (mul_ne_zero (Complex.ofReal_ne_zero.mpr hw) Complex.I_ne_zero),
    norm_div]
  exact div_le_div_of_nonneg_right ((norm_sub_le (wave w y) (wave w x)).trans
    (by rw [norm_wave, norm_wave, one_add_one_eq_two])) (norm_nonneg _)

private lemma corr_wave_bound {v w x y : ℝ} (hne : v ≠ w) (hxy : 0 < y - x) :
    ‖corr (wave v) (wave w) x y‖ ≤ (2 / ‖((v - w : ℝ) : ℂ) * Complex.I‖) / (y - x) := by
  simpa only [corr, wave_sub, norm_div, Complex.norm_real, Real.norm_of_nonneg hxy.le] using
    div_le_div_of_nonneg_right
      (wave_integral_bound x y (v - w) (sub_pos.mp hxy).le (sub_ne_zero.mpr hne)) hxy.le

/-- No uniform spacing is needed between distinct fixed frequencies. -/
theorem asymptotic_orthogonality (hT : Tendsto (fun n ↦ b n - a n) l atTop)
    {v w : ℝ} (hne : v ≠ w) :
    Tendsto (fun n ↦ corr (wave v) (wave w) (a n) (b n)) l (𝓝 0) :=
  tendsto_zero_iff_norm_tendsto_zero.mpr <|
    squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
      ((hT.eventually (eventually_gt_atTop 0)).mono fun _ h ↦ corr_wave_bound hne h)
      (tendsto_const_nhds.div_atTop hT)

private lemma corr_wave_diag (hT : Tendsto (fun n ↦ b n - a n) l atTop) (v : ℝ) (z : ℂ) :
    Tendsto (fun n ↦ z * corr (wave v) (wave v) (a n) (b n)) l (𝓝 z) :=
  tendsto_const_nhds.congr' ((hT.eventually (eventually_gt_atTop 0)).mono fun _ h ↦
    (by simp only [corr_wave_self v (sub_pos.mp h), mul_one]))

open scoped Classical in
private lemma corr_poly_term (hT : Tendsto (fun n ↦ b n - a n) l atTop)
    (hω : Function.Injective ω) (c : ι → ℂ) (i j : ι) :
    Tendsto (fun n ↦ c j * corr (wave (ω j)) (wave (ω i)) (a n) (b n)) l
      (𝓝 (if j = i then c j else 0)) :=
  if h : j = i then by simpa [h] using corr_wave_diag hT (ω i) (c i)
  else by simpa only [ite_eq_right h, mul_zero] using
    (asymptotic_orthogonality hT (hω.ne h)).const_mul (c j)

open scoped Classical in
private lemma poly_coeff (hT : Tendsto (fun n ↦ b n - a n) l atTop)
    (hω : Function.Injective ω) (c : ι → ℂ) (B : Finset ι) (i : ι) (hi : i ∈ B) :
    Tendsto (fun n ↦ corr (poly ω c B) (wave (ω i)) (a n) (b n)) l (𝓝 (c i)) := by
  simpa only [corr_poly (wave_L2 _), Finset.sum_ite_eq', ite_eq_left hi] using
    tendsto_finsetSum B (fun j _ ↦ corr_poly_term hT hω c i j)

private lemma corr_poly_limit (hf : LocalL2 f) (B : Finset ι)
    (hcoef : ∀ i ∈ B, Tendsto (fun n ↦ corr f (wave (ω i)) (a n) (b n)) l (𝓝 (c i))) :
    Tendsto (fun n ↦ corr (poly ω c B) f (a n) (b n)) l
      (𝓝 ↑(∑ i ∈ B, ‖c i‖ ^ 2)) := by
  simpa only [corr_poly hf, Function.comp_def, conj_corr, Complex.mul_conj,
    Complex.normSq_eq_norm_sq, Complex.ofReal_sum] using
    tendsto_finsetSum B (fun i hi ↦
      ((Complex.continuous_conj.tendsto _).comp (hcoef i hi)).const_mul (c i))

/-- The limiting mean square of any fixed finite trigonometric polynomial. -/
theorem poly_mean_square (hT : Tendsto (fun n ↦ b n - a n) l atTop)
    (hω : Function.Injective ω) (c : ι → ℂ) (B : Finset ι) :
    Tendsto (fun n ↦ meanSquare (poly ω c B) (a n) (b n)) l (𝓝 (∑ i ∈ B, ‖c i‖ ^ 2)) :=
  tendsto_ofReal_iff.mp (by
    simpa only [corr_self] using
      corr_poly_limit (poly_L2 ω c B) B (poly_coeff hT hω c B))

/-- The exact energy captured by a fixed finite polynomial. Only the coefficients
in the selected finite set are needed. The two mean squares may both tend to infinity. -/
theorem projection_limit (hf : LocalL2 f) (hT : Tendsto (fun n ↦ b n - a n) l atTop)
    (hω : Function.Injective ω) (B : Finset ι)
    (hcoef : ∀ i ∈ B, Tendsto (fun n ↦ corr f (wave (ω i)) (a n) (b n)) l (𝓝 (c i))) :
    Tendsto (fun n ↦ meanSquare f (a n) (b n) - meanSquare (f - poly ω c B) (a n) (b n))
      l (𝓝 (∑ i ∈ B, ‖c i‖ ^ 2)) :=
  let h := corr_poly_limit hf B hcoef
  let hp := corr_poly_limit (poly_L2 ω c B) B (poly_coeff hT hω c B)
  tendsto_ofReal_iff.mp (by
    simpa only [Function.comp_def, Complex.conj_ofReal,
      add_sub_cancel_right, captured hf (poly_L2 ω c B)] using
      (h.add ((Complex.continuous_conj.tendsto _).comp h)).sub hp)

private lemma mean_nonneg (h : ℝ → ℂ) {x y : ℝ} (hxy : 0 < y - x) :
    0 ≤ meanSquare h x y :=
  div_nonneg (integral_nonneg fun t ↦ sq_nonneg ‖h t‖) hxy.le

private lemma captured_le (hT : Tendsto (fun n ↦ b n - a n) l atTop) (h p : ℝ → ℂ) :
    ∀ᶠ n in l, meanSquare h (a n) (b n) - meanSquare (h - p) (a n) (b n) ≤
      meanSquare h (a n) (b n) :=
  (hT.eventually (eventually_gt_atTop 0)).mono fun _ hxy ↦
    sub_le_self _ (mean_nonneg (h - p) hxy)

/-- A sharp eventual lower bound, without requiring any a priori upper bound. -/
theorem finite_lower (hf : LocalL2 f) (hT : Tendsto (fun n ↦ b n - a n) l atTop)
    (hω : Function.Injective ω) (B : Finset ι)
    (hcoef : ∀ i ∈ B, Tendsto (fun n ↦ corr f (wave (ω i)) (a n) (b n)) l (𝓝 (c i)))
    {r : ℝ} (hr : r < ∑ i ∈ B, ‖c i‖ ^ 2) :
    ∀ᶠ n in l, r < meanSquare f (a n) (b n) :=
  (((projection_limit hf hT hω B hcoef).eventually (lt_mem_nhds hr)).and
    (captured_le hT f (poly ω c B))).mono fun _ h ↦ lt_of_lt_of_le h.1 h.2

private lemma finite_liminf [l.NeBot] (hf : LocalL2 f)
    (hT : Tendsto (fun n ↦ b n - a n) l atTop)
    (hω : Function.Injective ω) (B : Finset ι)
    (hcoef : ∀ i ∈ B, Tendsto (fun n ↦ corr f (wave (ω i)) (a n) (b n)) l (𝓝 (c i))) :
    ENNReal.ofReal (∑ i ∈ B, ‖c i‖ ^ 2) ≤
      liminf (fun n ↦ ENNReal.ofReal (meanSquare f (a n) (b n))) l :=
  (ENNReal.tendsto_ofReal (projection_limit hf hT hω B hcoef)).liminf_eq.symm.le.trans
    (liminf_le_liminf ((captured_le hT f (poly ω c B)).mono
      fun _ h ↦ ENNReal.ofReal_le_ofReal h))

/-- Bessel's inequality with a lower limit in the extended nonnegative reals.
Both the family and the averaging filter can be arbitrary. -/
theorem tsum_le_liminf [l.NeBot] (hf : LocalL2 f) (hT : Tendsto (fun n ↦ b n - a n) l atTop)
    (hω : Function.Injective ω)
    (hcoef : ∀ i, Tendsto (fun n ↦ corr f (wave (ω i)) (a n) (b n)) l (𝓝 (c i))) :
    (∑' i, ENNReal.ofReal (‖c i‖ ^ 2)) ≤
      liminf (fun n ↦ ENNReal.ofReal (meanSquare f (a n) (b n))) l := by
  simpa only [ENNReal.tsum_eq_iSup_sum, ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ sq_nonneg _)]
    using iSup_le (fun B ↦ finite_liminf hf hT hω B (fun i _ ↦ hcoef i))

/-- Even one recurrent upper bound forces square summability, with the same bound. -/
theorem square_summable (hf : LocalL2 f) (hT : Tendsto (fun n ↦ b n - a n) l atTop)
    (hω : Function.Injective ω)
    (hcoef : ∀ i, Tendsto (fun n ↦ corr f (wave (ω i)) (a n) (b n)) l (𝓝 (c i)))
    {C : ℝ} (hbound : ∃ᶠ n in l, meanSquare f (a n) (b n) ≤ C) :
    Summable (fun i ↦ ‖c i‖ ^ 2) ∧ (∑' i, ‖c i‖ ^ 2) ≤ C :=
  let h : ∀ B : Finset ι, (∑ i ∈ B, ‖c i‖ ^ 2) ≤ C := fun B ↦
    not_lt.mp fun hlt ↦ hbound <| (finite_lower hf hT hω B (fun i _ ↦ hcoef i) hlt).mono
      fun _ ht ↦ not_le.mpr ht
  let hs := summable_of_sum_le (fun i ↦ sq_nonneg ‖c i‖) h
  ⟨hs, hs.tsum_le_of_sum_le h⟩

/-- Divergence of the square sum forces divergence along the entire averaging filter. -/
theorem mean_tendsto_atTop (hf : LocalL2 f) (hT : Tendsto (fun n ↦ b n - a n) l atTop)
    (hω : Function.Injective ω)
    (hcoef : ∀ i, Tendsto (fun n ↦ corr f (wave (ω i)) (a n) (b n)) l (𝓝 (c i)))
    (hdiv : ¬ Summable (fun i ↦ ‖c i‖ ^ 2)) :
    Tendsto (fun n ↦ meanSquare f (a n) (b n)) l atTop :=
  tendsto_atTop.2 fun C ↦ not_not.mp fun hn ↦
    hdiv (square_summable hf hT hω hcoef (C := C)
      (fun h ↦ hn <| h.mono fun _ h' ↦ (lt_of_not_ge h').le)).1

section Cutoff

open Set

/-- A smooth test of one Fourier mode at scale `T`. -/
def testWave (v : ℝ) (w : ℝ → ℝ) (T t : ℝ) : ℂ := wave v t * w (t / T)

/-- The weighted coefficient limits preceding (2). -/
def Tested (h : ℝ → ℂ) (v : ℝ) (c : ℂ) (U : ℕ → ℝ) : Prop :=
  ∀ w : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) w → tsupport w ⊆ Ioo 0 1 →
    Tendsto (fun j ↦ corr h (testWave v w (U j)) 0 (U j)) atTop
      (𝓝 (c * ↑(∫ t in Ioo (0 : ℝ) 1, w t)))

private def cutoff (n : ℕ) : ContDiffBump (1 / 2 : ℝ) where
  rIn := 1 / 2 - (1 / 2) ^ n / 4
  rOut := 1 / 2 - (1 / 2) ^ n / 8
  rIn_pos := by linarith [pow_le_one₀ (n := n) (by norm_num : 0 ≤ (1 / 2 : ℝ)) (by norm_num)]
  rIn_lt_rOut := by linarith [show (0 : ℝ) < (1 / 2) ^ n by positivity]

private lemma support_cutoff (n : ℕ) : tsupport (cutoff n) ⊆ Ioo 0 1 :=
  fun t ht ↦
    have hR : (cutoff n).rOut < 1 / 2 := sub_lt_self _ (by positivity)
    have hm : dist t (1 / 2) ≤ (cutoff n).rOut :=
      Metric.mem_closedBall.mp ((cutoff n).tsupport_eq ▸ ht)
    have he : |t - 1 / 2| < 1 / 2 := (Real.dist_eq _ _).symm ▸ hm.trans_lt hR
    ⟨by linarith [(abs_lt.mp he).1], by linarith [(abs_lt.mp he).2]⟩

private lemma cutoff_eq {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    ∀ᶠ n in atTop, cutoff n t = 1 :=
  have hp := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have ht' : dist t (1 / 2) < 1 / 2 := by
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hi : Tendsto (fun n ↦ (cutoff n).rIn) atTop (𝓝 (1 / 2)) := by
    simpa only [cutoff, zero_div, sub_zero] using! (hp.div_const 4).const_sub (1 / 2)
  (hi.eventually (lt_mem_nhds ht')).mono fun n h ↦
    (cutoff n).one_of_mem_closedBall (Metric.mem_closedBall.mpr h.le)

private lemma cutoff_limit (q : ℝ → ℝ) (hq : Continuous q)
    (hb : ∀ u ∈ Icc (0 : ℝ) 1, ‖q u‖ ≤ 1) :
    Tendsto (fun n ↦ ∫ t in Ioo (0 : ℝ) 1, q (cutoff n t)) atTop (𝓝 (q 1)) := by
  simpa only [setIntegral_const, Real.volume_real_Ioo_of_le zero_le_one, sub_zero, one_smul]
    using tendsto_integral_of_dominated_convergence (μ := volume.restrict (Ioo (0 : ℝ) 1))
      (F := fun n t ↦ q (cutoff n t)) (f := fun _ ↦ q 1) (fun _ ↦ 1)
      (fun n ↦ (hq.comp (cutoff n).continuous).aestronglyMeasurable) (integrable_const _)
      (fun n ↦ Eventually.of_forall fun _ ↦ hb _ ⟨(cutoff n).nonneg, (cutoff n).le_one⟩)
      (ae_restrict_of_forall_mem measurableSet_Ioo fun _ ht ↦
        tendsto_const_nhds.congr' ((cutoff_eq ht).mono fun _ h ↦ congrArg q h.symm))

private lemma integral_cs {f g : ℝ → ℂ} (hf : LocalL2 f) (hg : LocalL2 g) (T : ℝ) :
    ‖∫ t in Ioc 0 T, f t * conj (g t)‖ ≤
      √(∫ t in Ioc 0 T, ‖f t‖ ^ 2) * √(∫ t in Ioc 0 T, ‖g t‖ ^ 2) :=
  have hs : (ENNReal.ofReal 2) = 2 := by norm_num
  have h := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
    (hs.symm ▸ hf 0 T) (hs.symm ▸ hg 0 T)
  (norm_integral_le_integral_norm _).trans (by
    simpa only [norm_mul, Complex.norm_conj, Real.rpow_two, Real.sqrt_eq_rpow] using h)

private lemma corr_cs {f g : ℝ → ℂ} (hf : LocalL2 f) (hg : LocalL2 g) {T : ℝ} (hT : 0 < T) :
    ‖corr f g 0 T‖ ≤ √(meanSquare f 0 T) * √(meanSquare g 0 T) :=
  have hn (k : ℝ → ℂ) : 0 ≤ ∫ t in Ioc 0 T, ‖k t‖ ^ 2 :=
    integral_nonneg fun _ ↦ sq_nonneg _
  by simpa only [corr, meanSquare, sub_zero, norm_div, Complex.norm_real,
    Real.norm_of_nonneg hT.le, Real.sqrt_div (hn _), div_mul_div_comm, Real.mul_self_sqrt hT.le]
    using div_le_div_of_nonneg_right (integral_cs hf hg T) hT.le

private lemma test_L2 (v T : ℝ) (n : ℕ) : LocalL2 (testWave v (cutoff n) T) :=
  fun _ _ ↦ MemLp.of_bound
    ((show Continuous (testWave v (cutoff n) T) from
      (show Continuous (wave v) by unfold wave; fun_prop).mul
        (Complex.continuous_ofReal.comp ((cutoff n).continuous.comp
          (continuous_id.div_const T)))).aestronglyMeasurable) 1
    (Eventually.of_forall fun t ↦ by
      simpa only [testWave, norm_mul, norm_wave, one_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (cutoff n).nonneg] using
        (cutoff n).le_one (x := t / T))

private def loss (n : ℕ) : ℝ := ∫ t in Ioo (0 : ℝ) 1, (1 - cutoff n t) ^ 2

private lemma loss_limit : Tendsto loss atTop (𝓝 0) :=
  have hb : ∀ u ∈ Icc (0 : ℝ) 1, ‖(1 - u) ^ 2‖ ≤ 1 := fun u hu ↦ by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (1 - u))] using
      pow_le_one₀ (n := 2) (sub_nonneg.mpr hu.2) (sub_le_self 1 hu.1)
  by simpa [loss] using! cutoff_limit (fun u ↦ (1 - u) ^ 2) (by fun_prop) hb

private lemma defect_mean (v : ℝ) {T : ℝ} (hT : 0 < T) (n : ℕ) :
    meanSquare (wave v - testWave v (cutoff n) T) 0 T = loss n :=
  have he (t : ℝ) :
      ‖(wave v - testWave v (cutoff n) T) t‖ ^ 2 = (1 - cutoff n (t / T)) ^ 2 := by
    rw [Pi.sub_apply, testWave, ← mul_one_sub, norm_mul, norm_wave, one_mul,
      ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hi := intervalIntegral.integral_comp_div (a := 0) (b := T)
    (fun t ↦ (1 - cutoff n t) ^ 2) hT.ne'
  by
    simp only [meanSquare, he, sub_zero, ← intervalIntegral.integral_of_le hT.le, hi,
      zero_div, div_self hT.ne', intervalIntegral.integral_of_le zero_le_one,
      smul_eq_mul, mul_div_cancel_left₀ _ hT.ne', integral_Ioc_eq_integral_Ioo, loss]

private lemma test_distance {h : ℝ → ℂ} (hf : LocalL2 h) (v : ℝ) (n : ℕ)
    {T C : ℝ} (hT : 0 < T) (hb : meanSquare h 0 T ≤ C) :
    dist (corr h (wave v) 0 T) (corr h (testWave v (cutoff n) T) 0 T) ≤ √C * √(loss n) :=
  let hw := test_L2 v T n
  have hsub : LocalL2 (wave v - testWave v (cutoff n) T) :=
    fun x y ↦ (wave_L2 v x y).sub (hw x y)
  by
    rw [dist_eq_norm, ← corr_sub_right (wave_L2 v) hw hf, ← defect_mean v hT]
    exact (corr_cs hf hsub hT).trans (mul_le_mul_of_nonneg_right
      (Real.sqrt_le_sqrt hb) (Real.sqrt_nonneg _))

private def testLimit (c : ℂ) (n : ℕ) : ℂ :=
  c * ↑(∫ t in Ioo (0 : ℝ) 1, cutoff n t)

private lemma testLimit_tendsto (c : ℂ) : Tendsto (testLimit c) atTop (𝓝 c) :=
  have hm : Tendsto (fun n ↦ ∫ t in Ioo (0 : ℝ) 1, cutoff n t) atTop (𝓝 1) :=
    cutoff_limit id continuous_id fun u hu ↦ by
      simpa only [id, Real.norm_eq_abs, abs_of_nonneg hu.1] using hu.2
  by simpa only [Complex.ofReal_one, mul_one] using!
    (tendsto_ofReal_iff.mpr hm).const_mul c

/-- Bounded mean square allows us to pass from smooth tests supported strictly
inside the unit interval to the unweighted Fourier coefficient, as in (2). -/
theorem remove_cutoff {h : ℝ → ℂ} (hf : LocalL2 h) {U : ℕ → ℝ}
    (hU : Tendsto U atTop atTop) {C : ℝ}
    (hb : ∀ᶠ j in atTop, meanSquare h 0 (U j) ≤ C)
    {v : ℝ} {c : ℂ} (ht : Tested h v c U) :
    Tendsto (fun j ↦ corr h (wave v) 0 (U j)) atTop (𝓝 c) :=
  have he : Tendsto (fun n ↦ √C * √(loss n) + dist (testLimit c n) c) atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero, mul_zero, dist_self, add_zero] using
      (loss_limit.sqrt.const_mul (√C)).add
        ((testLimit_tendsto c).dist (tendsto_const_nhds (x := c)))
  Metric.tendsto_nhds.mpr fun ε hε ↦
    (he.eventually_lt_const hε).exists.elim fun n hn ↦
      have hd : 0 < ε - (√C * √(loss n) + dist (testLimit c n) c) := sub_pos.mpr hn
      let hm := ht (cutoff n) (cutoff n).contDiff (support_cutoff n)
      (((Metric.tendsto_nhds.mp hm _ hd).and hb).and
        (hU.eventually (eventually_gt_atTop 0))).mono fun j hj ↦
          have hl := test_distance hf v n hj.2 hj.1.2
          have hu : dist (corr h (testWave v (cutoff n) (U j)) 0 (U j)) (testLimit c n) <
              ε - (√C * √(loss n) + dist (testLimit c n) c) := hj.1.1
          lt_of_le_of_lt (dist_triangle4 _ (corr h (testWave v (cutoff n) (U j)) 0 (U j))
            (testLimit c n) _) (by linarith)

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
  simp [riemannZeta_two, inv_div]

private lemma count_mono : Monotone count :=
  fun _ _ h ↦ Nat.cast_le.mpr <| Finset.card_le_card <|
    Finset.filter_subset_filter Squarefree (Finset.Icc_subset_Icc_right (Nat.floor_mono h))

private lemma exp_decay : Antitone (fun t : ℝ ↦ Real.exp (-t / 4)) :=
  fun _ _ h ↦ Real.exp_monotone (div_le_div_of_nonneg_right (neg_le_neg h) (by positivity))

/-- Local integrability needed for the projection argument follows from monotonicity. -/
theorem signal_localL2 : LocalL2 signal :=
  fun x y ↦
    let h₁ : MemLp (fun t ↦ Real.exp (-t / 4)) ∞ (volume.restrict (Set.Icc x y)) :=
      (exp_decay.antitoneOn _).memLp_isCompact isCompact_Icc
    let h₂ : MemLp (fun t ↦ count (Real.exp t)) 2 (volume.restrict (Set.Icc x y)) :=
      ((count_mono.comp Real.exp_monotone).monotoneOn _).memLp_isCompact isCompact_Icc
    let h₃ : MemLp Real.exp 2 (volume.restrict (Set.Icc x y)) :=
      (Real.exp_monotone.monotoneOn _).memLp_isCompact isCompact_Icc
    (h₁.fun_mul (h₂.sub (h₃.const_mul (6 / Real.pi ^ 2)))).ofReal.mono_measure
      (Measure.restrict_mono Set.Ioc_subset_Icc_self le_rfl)

private lemma injective_frequency (rh : RiemannHypothesis) : Function.Injective frequency :=
  fun ρ σ h ↦ Subtype.ext (Complex.ext
    ((rh ρ.val ρ.property.1 ρ.property.2.1 ρ.property.2.2).trans
      (rh σ.val σ.property.1 σ.property.2.1 σ.property.2.2).symm)
    (by simpa [frequency] using h))

private lemma change_integrand (t : ℝ) :
    ‖signal t‖ ^ 2 =
      error (Real.exp t) ^ 2 / Real.exp t ^ (3 / 2 : ℝ) * Real.exp t := by
  rw [signal, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, sq (Real.exp (-t / 4)),
    ← Real.exp_add, ← Real.exp_mul, div_eq_mul_inv (error (Real.exp t) ^ 2),
    ← Real.exp_neg, mul_assoc, ← Real.exp_add, mul_comm (error (Real.exp t) ^ 2)]
  ring_nf

/-- The logarithmic change of variable for the actual counting function.
Monotone substitution accommodates its jumps at the integers. -/
theorem logMean_eq {X : ℝ} (hX : 1 ≤ X) :
    logMean X = meanSquare signal 0 (Real.log X) := by
  simpa only [logMean, meanSquare, sub_zero, ← intervalIntegral.integral_of_le (Real.log_nonneg hX),
    change_integrand, Function.comp_apply, Real.exp_zero, Real.exp_log (zero_lt_one.trans_le hX)]
    using congrArg (fun v ↦ v / Real.log X)
      (intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
        (a := 0) (b := Real.log X) (g := fun x ↦ error x ^ 2 / x ^ (3 / 2 : ℝ))
        Real.continuous_exp.continuousOn (fun t _ ↦ Real.hasDerivAt_exp t)
        (fun t _ ↦ (Real.exp_pos t).le)).symm

/-- The precise coefficient input of (2) for a sequence of logarithmic interval lengths. -/
def FourierLimits (U : ℕ → ℝ) : Prop :=
  ∀ ρ : ZeroZeta,
    Tendsto (fun j ↦ corr signal (wave (frequency ρ)) 0 (U j)) atTop (𝓝 (coefficient ρ))

private lemma zero_left {U : ℕ → ℝ} (hU : Tendsto U atTop atTop) :
    Tendsto (fun j ↦ U j - (fun _ ↦ (0 : ℝ)) j) atTop atTop := by
  simpa using hU

/-- Section 2 after (2), on any given sequence satisfying the stated limits. -/
theorem coefficient_sum_le (rh : RiemannHypothesis) {U : ℕ → ℝ} (hU : Tendsto U atTop atTop)
    (hcoef : FourierLimits U) :
    (∑' ρ, ENNReal.ofReal (‖coefficient ρ‖ ^ 2)) ≤
      liminf (fun j ↦ ENNReal.ofReal (meanSquare signal 0 (U j))) atTop :=
  tsum_le_liminf signal_localL2 (zero_left hU) (injective_frequency rh) hcoef

section RealZeta

open Set Asymptotics

/-- The fractional part above one. Its Mellin transform removes the pole at one. -/
private def fraction : ℝ → ℂ :=
  (Ioi (1 : ℝ)).indicator fun t ↦ ↑(t - ⌊t⌋₊ : ℝ)

private lemma fraction_bound (t : ℝ) : ‖fraction t‖ ≤ 1 :=
  if ht : t ∈ Ioi (1 : ℝ) then by
    simpa only [fraction, indicator_of_mem ht, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr (Nat.floor_le (zero_le_one.trans (le_of_lt ht))))]
      using (sub_le_iff_le_add'.mpr (Nat.lt_floor_add_one t).le)
  else by simp [fraction, indicator_of_notMem ht]

private lemma fraction_local : LocallyIntegrableOn fraction (Ioi 0) :=
  have hf : Monotone (fun x : ℝ ↦ (⌊x⌋₊ : ℝ)) :=
    fun _ _ h ↦ Nat.cast_le.mpr (Nat.floor_mono h)
  have h : LocallyIntegrable fraction := locallyIntegrable_iff.mpr fun K hK ↦
    have : IsFiniteMeasure (volume.restrict K) := ⟨by
      simpa only [Measure.restrict_apply_univ] using hK.measure_lt_top (μ := volume)⟩
    (MemLp.of_bound (p := 1) (f := fraction)
      ((Measurable.indicator (Complex.continuous_ofReal.measurable.comp
        (measurable_id.sub hf.measurable)) measurableSet_Ioi).aestronglyMeasurable)
      1 (Eventually.of_forall fraction_bound)).integrable le_rfl
  h.locallyIntegrableOn _

private lemma fraction_top : fraction =O[atTop] (fun t : ℝ ↦ t ^ (-(0 : ℝ))) :=
  isBigO_of_le _ fun t ↦ by simpa using fraction_bound t

private lemma fraction_bot (r : ℝ) : fraction =O[𝓝[>] 0] (fun t : ℝ ↦ t ^ (-r)) :=
  IsBigO.of_bound 1 <| ((gt_mem_nhds (zero_lt_one : (0 : ℝ) < 1)).filter_mono
    nhdsWithin_le_nhds).mono fun t h ↦ by
      simp [fraction, indicator_of_notMem (show t ∉ Ioi (1 : ℝ) from not_lt.mpr h.le)]

private lemma fraction_conv {s : ℂ} (hs : 0 < s.re) : MellinConvergent fraction (-s) :=
  mellinConvergent_of_isBigO_rpow fraction_local fraction_top (by simpa)
    (fraction_bot ((-s).re - 1)) (sub_one_lt _)

private lemma fraction_diff {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (mellin fraction) (-s) :=
  mellin_differentiableAt_of_isBigO_rpow fraction_local fraction_top (by simpa)
    (fraction_bot ((-s).re - 1)) (sub_one_lt _)

private lemma zeta_floor {s : ℂ} (hs : 1 < s.re) :
    riemannZeta s =
      s * ∫ t in Ioi (1 : ℝ), (⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(s + 1)) :=
  have hO : (fun n ↦ ∑ _ ∈ Finset.Icc 1 n, ‖(1 : ℂ)‖) =O[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (1 : ℝ) :=
    isBigO_of_le _ fun n ↦ by simp [Nat.card_Icc]
  by simpa [LSeries_one_eq_riemannZeta hs, Nat.card_Icc] using
    (LSeries_eq_mul_integral' 1 zero_le_one hs hO)

private def weightedFrac (s : ℂ) (t : ℝ) : ℂ := (t : ℂ) ^ (-s - 1) * fraction t

private lemma fraction_int (s : ℂ) :
    mellin fraction (-s) = ∫ t in Ioi 1, weightedFrac s t :=
  have h : ∀ t, t ∉ Ioi (1 : ℝ) → weightedFrac s t = 0 :=
    fun _ ht ↦ by simp [weightedFrac, fraction, indicator_of_notMem ht]
  have h' : ∀ t, t ∉ Ioi (0 : ℝ) → weightedFrac s t = 0 :=
    fun t ht ↦ h t (fun ha ↦ ht (Ioi_subset_Ioi zero_le_one ha))
  (setIntegral_eq_integral_of_forall_compl_eq_zero h').trans
    (setIntegral_eq_integral_of_forall_compl_eq_zero h).symm

private lemma split_term (s : ℂ) {t : ℝ} (ht : t ∈ Ioi (1 : ℝ)) :
    (⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(s + 1)) = (t : ℂ) ^ (-s) - weightedFrac s t :=
  have ht' : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (zero_lt_one.trans ht).ne'
  by
    rw [weightedFrac, fraction, indicator_of_mem ht, Complex.ofReal_sub, Complex.ofReal_natCast,
      neg_add', Complex.cpow_sub _ _ ht', Complex.cpow_one]
    field_simp
    ring

private lemma zeta_fraction {s : ℂ} (hs : 1 < s.re) :
    riemannZeta s = s * (1 / (s - 1) - mellin fraction (-s)) :=
  have hneg : (-s).re < -1 := by simpa
  have hfrac : IntegrableOn (weightedFrac s) (Ioi 1) :=
    (show IntegrableOn (weightedFrac s) (Ioi 0) volume from
      fraction_conv (zero_lt_one.trans hs)).mono_set (Ioi_subset_Ioi zero_le_one)
  by
    rw [zeta_floor hs, setIntegral_congr_fun measurableSet_Ioi (fun _ ht ↦ split_term s ht),
      integral_sub (integrableOn_Ioi_cpow_of_lt hneg zero_lt_one) hfrac,
      integral_Ioi_cpow_of_lt hneg zero_lt_one, Complex.ofReal_one, Complex.one_cpow,
      show -s + 1 = -(s - 1) by ring, neg_div_neg_eq, fraction_int]

private def regular (s : ℂ) : ℂ := s * (1 - (s - 1) * mellin fraction (-s))

private lemma zeta_regular {s : ℂ} (hs : 1 < s.re) : riemannZeta₁ s = regular s :=
  have h : s ≠ 1 := fun he ↦ hs.ne' (by rw [he, Complex.one_re])
  calc
    _ = (s - 1) * riemannZeta s := by
      rw [riemannZeta_eq_inv_sub_mul h, mul_inv_cancel_left₀ (sub_ne_zero.mpr h)]
    _ = regular s := by
      rw [zeta_fraction hs, regular, mul_left_comm, mul_sub, one_div,
        mul_inv_cancel₀ (sub_ne_zero.mpr h)]

private lemma regular_diff {s : ℂ} (hs : 0 < s.re) : DifferentiableAt ℂ regular s :=
  have hm : DifferentiableAt ℂ (fun z ↦ mellin fraction (-z)) s :=
    (fraction_diff hs).comp s (differentiableAt_id.neg)
  differentiableAt_id.mul ((differentiableAt_const (1 : ℂ)).sub
    ((differentiableAt_id.sub (differentiableAt_const (1 : ℂ))).mul hm))

private lemma regular_continuation {s : ℂ} (hs : 0 < s.re) : riemannZeta₁ s = regular s :=
  have hD : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hf := differentiable_riemannZeta₁.differentiableOn.analyticOnNhd hD
  have hg : DifferentiableOn ℂ regular {z : ℂ | 0 < z.re} :=
    fun _ hz ↦ (regular_diff hz).differentiableWithinAt
  have hc : IsPreconnected {z : ℂ | 0 < z.re} :=
    (convex_halfSpace_gt Complex.reLm.isLinear 0).isPreconnected
  have he : riemannZeta₁ =ᶠ[𝓝 2] regular :=
    ((Complex.continuous_re.tendsto 2).eventually (lt_mem_nhds
      (show 1 < (2 : ℂ).re by norm_num))).mono fun _ h ↦ zeta_regular h
  hf.eqOn_of_preconnected_of_eventuallyEq (hg.analyticOnNhd hD) hc
    (show 0 < (2 : ℂ).re by norm_num) he hs

private def realWeight (x t : ℝ) : ℝ := t ^ (-x - 1) * (t - ⌊t⌋₊)

private lemma real_mellin (x : ℝ) :
    mellin fraction (-(x : ℂ)) = ↑(∫ t in Ioi 1, realWeight x t) :=
  have he : ∀ t ∈ Ioi (1 : ℝ), weightedFrac x t = (realWeight x t : ℂ) :=
    fun t ht ↦ by
      rw [weightedFrac, fraction, indicator_of_mem ht, realWeight, Complex.ofReal_mul,
        Complex.ofReal_cpow (zero_le_one.trans (le_of_lt ht)), Complex.ofReal_sub (-x),
        Complex.ofReal_one, Complex.ofReal_neg]
  (fraction_int x).trans
    ((setIntegral_congr_fun measurableSet_Ioi he).trans integral_complex_ofReal)

private lemma positive_regular (x : ℝ) (hx : 0 < x) (hx' : x < 1) :
    (regular x).re > 0 :=
  have hi : 0 ≤ ∫ t in Ioi 1, realWeight x t :=
    setIntegral_nonneg measurableSet_Ioi fun t ht ↦
      have ht' := zero_le_one.trans (le_of_lt ht)
      mul_nonneg (Real.rpow_nonneg ht' _) (sub_nonneg.mpr (Nat.floor_le ht'))
  have hp : 0 < x * (1 - (x - 1) * ∫ t in Ioi 1, realWeight x t) :=
    mul_pos hx (sub_pos.mpr <| lt_of_le_of_lt
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx'.le) hi) zero_lt_one)
  by simpa only [regular, real_mellin, ← Complex.ofReal_one, ← Complex.ofReal_sub,
    ← Complex.ofReal_mul, Complex.ofReal_re] using hp

/-- Nonvanishing on the real interval `(0,1)` via the Mellin transform of the
fractional part, continued from the absolutely convergent Dirichlet series. -/
theorem zeta_nonzero_in_strip {x : ℝ} (hx : 0 < x) (hx' : x < 1) :
    riemannZeta (x : ℂ) ≠ 0 :=
  have h : (x : ℂ) ≠ 1 := Complex.ofReal_ne_one.mpr hx'.ne
  have hh : regular x ≠ 0 := fun he ↦
    (positive_regular x hx hx').ne' (by rw [he, Complex.zero_re])
  by
    rw [riemannZeta_eq_inv_sub_mul h, regular_continuation (show 0 < (x : ℂ).re from hx)]
    exact mul_ne_zero (inv_ne_zero (sub_ne_zero.mpr h)) hh

private lemma two_thirds_nonzero : riemannZeta (2 / 3) ≠ 0 := by
  simpa using zeta_nonzero_in_strip (x := 2 / 3) (by norm_num) (by norm_num)

end RealZeta

/-- Input from the pole argument. Only uncancelled zeros to the right of or on
the critical line are constrained. This condition is not asserted here. -/
def PoleRestriction : Prop :=
  ∀ z : ℂ, riemannZeta z = 0 → 1 / 2 ≤ z.re → riemannZeta (z / 2) ≠ 0 →
    z.re = 1 / 2 ∧ deriv riemannZeta z ≠ 0

private lemma gamma_nonzero (ρ : ZeroZeta) : ρ.val.Gammaℝ ≠ 0 :=
  fun hg ↦
    let h : ∃ n : ℕ, ρ.val = -(2 * n) := Complex.Gammaℝ_eq_zero_iff.mp hg
    h.elim fun n hn ↦
      match n with
      | 0 => (show riemannZeta ρ.val ≠ 0 by norm_num [hn, riemannZeta_zero]) ρ.property.1
      | k + 1 => ρ.property.2.1 ⟨k, by simpa [neg_mul] using hn⟩

private lemma zero_ne_zero (ρ : ZeroZeta) : ρ.val ≠ 0 :=
  fun h ↦ (show riemannZeta ρ.val ≠ 0 by norm_num [h, riemannZeta_zero]) ρ.property.1

private lemma reflect_zero (ρ : ZeroZeta) : riemannZeta (1 - ρ.val) = 0 :=
  let h : completedRiemannZeta ρ.val / ρ.val.Gammaℝ = 0 :=
    (riemannZeta_def_of_ne_zero (zero_ne_zero ρ)).symm.trans ρ.property.1
  let hz := (div_eq_zero_iff.mp h).resolve_right (gamma_nonzero ρ)
  by rw [riemannZeta_def_of_ne_zero (sub_ne_zero.mpr ρ.property.2.2.symm),
    completedRiemannZeta_one_sub, hz, zero_div]

private lemma pos_nontrivial {z : ℂ} (hz : 0 < z.re) :
    ¬ ∃ n : ℕ, z = -2 * (↑n + 1) :=
  fun ⟨n, hn⟩ ↦
    have hh : 0 < (-2 * ((n : ℂ) + 1)).re := hn ▸ hz
    (show ¬ 0 < (-2 * ((n : ℂ) + 1)).re by
      norm_num [Complex.mul_re]
      positivity) hh

private def toZero (z : ℂ) (h : riemannZeta z = 0) (hp : 0 < z.re) : ZeroZeta :=
  ⟨z, h, pos_nontrivial hp, fun h1 ↦ riemannZeta_one_ne_zero (h1 ▸ h)⟩

private lemma below_one {z : ℂ} (h : riemannZeta z = 0) : z.re < 1 :=
  lt_of_not_ge fun he ↦ riemannZeta_ne_zero_of_one_le_re he h

private def RightZero (z : ℂ) : Prop := riemannZeta z = 0 ∧ 1 / 2 < z.re

private lemma cancelled (p : PoleRestriction) {z : ℂ} (h : RightZero z) :
    riemannZeta (z / 2) = 0 :=
  not_not.mp fun hn ↦ h.2.ne' (p z h.1 h.2.le hn).1

private lemma step_right (p : PoleRestriction) {z : ℂ} (h : RightZero z) :
    RightZero (1 - z / 2) :=
  have h₀ : 0 < (z / 2).re := by
    rw [Complex.div_ofNat_re]
    linarith [h.2]
  ⟨reflect_zero (toZero _ (cancelled p h) h₀), by
    rw [Complex.sub_re, Complex.one_re, Complex.div_ofNat_re]
    linarith [below_one h.1]⟩

private def orbit (z : ℂ) (n : ℕ) : ℂ := 2 / 3 + (-1 / 2) ^ n * (z - 2 / 3)

private lemma orbit_succ (z : ℂ) (n : ℕ) : orbit z (n + 1) = 1 - orbit z n / 2 := by
  simp only [orbit, pow_succ]
  ring

private lemma orbit_right (p : PoleRestriction) {z : ℂ} (h : RightZero z) :
    ∀ n, RightZero (orbit z n) :=
  Nat.rec (by simpa [orbit] using h)
    (fun n hn ↦ (orbit_succ z n).symm ▸ step_right p hn)

private lemma orbit_tendsto (z : ℂ) : Tendsto (orbit z) atTop (𝓝 (2 / 3)) :=
  have h : ‖(-1 / 2 : ℂ)‖ < 1 := by norm_num [norm_div]
  by simpa only [zero_mul, add_zero] using!
    ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one h).mul_const (z - 2 / 3)).const_add (2 / 3)

/-- Cancellation at every right-hand zero would iterate the affine map
`z ↦ 1 - z / 2`. Its attracting fixed point would itself be a zeta zero. -/
theorem cancellation_fixed_point (p : PoleRestriction) {z : ℂ} (hz : riemannZeta z = 0)
    (hr : 1 / 2 < z.re) : riemannZeta (2 / 3) = 0 :=
  isClosed_riemannZetaZeros.mem_of_tendsto (orbit_tendsto z)
    (Eventually.of_forall fun n ↦ (orbit_right p ⟨hz, hr⟩ n).1)

/-- The pole restriction rules out cancellation and implies RH. -/
theorem rh_of_pole_restriction (p : PoleRestriction) :
    RiemannHypothesis :=
  fun z hz hn h₁ ↦
    le_antisymm (le_of_not_gt fun hr ↦ two_thirds_nonzero (cancellation_fixed_point p hz hr))
      (le_of_not_gt fun hl ↦
        two_thirds_nonzero (cancellation_fixed_point p (reflect_zero ⟨z, hz, hn, h₁⟩)
          (by rw [Complex.sub_re, Complex.one_re]; linarith)))

private lemma critical (rh : RiemannHypothesis) (ρ : ZeroZeta) : ρ.val.re = 1 / 2 :=
  rh _ ρ.property.1 ρ.property.2.1 ρ.property.2.2

private lemma numerator_nonzero (rh : RiemannHypothesis) (ρ : ZeroZeta) :
    riemannZeta (ρ.val / 2) ≠ 0 :=
  fun h ↦
    have he : (ρ.val / 2).re = 1 / 4 := by
      rw [Complex.div_ofNat_re, critical rh]
      norm_num
    have hp : 0 < (ρ.val / 2).re := he.symm ▸ (by norm_num : (0 : ℝ) < 1 / 4)
    have hbad : (ρ.val / 2).re = 1 / 2 := critical rh (toZero _ h hp)
    (by linarith [he, hbad])

/-- On RH every numerator is nonzero, so the pole restriction forces simplicity. -/
theorem simple_of_pole_restriction (rh : RiemannHypothesis) (p : PoleRestriction) :
    SimpleZeros :=
  fun ρ ↦ (p _ ρ.property.1 (critical rh ρ).ge (numerator_nonzero rh ρ)).2

/-- The residue expression is a genuine quotient with nonzero numerator. -/
theorem coefficient_nonzero (rh : RiemannHypothesis) (hs : SimpleZeros) (ρ : ZeroZeta) :
    ρ.val * deriv riemannZeta ρ.val ≠ 0 ∧ coefficient ρ ≠ 0 :=
  let h := mul_ne_zero (zero_ne_zero ρ) (hs ρ)
  ⟨h, div_ne_zero (numerator_nonzero rh ρ) h⟩

/-- The zeta quotient in Section 2. -/
def transform (s : ℂ) : ℂ := riemannZeta s / (s * riemannZeta (2 * s))

private lemma regularized_transform (ρ : ZeroZeta) (u : ℂ) :
    riemannZeta (u / 2) / (u * slope riemannZeta ρ.val u) =
      (u / 2 - ρ.val / 2) * transform (u / 2) := by
  rw [slope_def_field, ρ.property.1, sub_zero, transform, mul_div_cancel₀ _ two_ne_zero,
    div_eq_mul_inv, mul_inv, inv_div, div_eq_mul_inv (riemannZeta (u / 2)), mul_inv,
    inv_div]
  ring

/-- After the linear substitution `u = 2s`, the regularized quotient tends to
the stated residue. This verifies the factor of two in the normalization. -/
theorem residue_limit (rh : RiemannHypothesis) (hs : SimpleZeros) (ρ : ZeroZeta) :
    Tendsto (fun u ↦ (u / 2 - ρ.val / 2) * transform (u / 2)) (𝓝[≠] ρ.val)
      (𝓝 (coefficient ρ)) :=
  have h₂ : ρ.val / 2 ≠ 1 := fun he ↦
    have h := congrArg Complex.re he
    (by rw [Complex.div_ofNat_re, Complex.one_re, critical rh] at h; norm_num at h)
  have hid : Tendsto id (𝓝[≠] ρ.val) (𝓝 ρ.val) := nhdsWithin_le_nhds
  let hn := (differentiableAt_riemannZeta h₂).continuousAt.tendsto.comp (hid.div_const 2)
  let hd := (differentiableAt_riemannZeta ρ.property.2.2).hasDerivAt.tendsto_slope
  (hn.div (hid.mul hd) (coefficient_nonzero rh hs ρ).1).congr (regularized_transform ρ)

/-- Bounded mean square along one sequence, allowing a finite initial segment. -/
def BoundedMeans (U : ℕ → ℝ) : Prop :=
  ∃ C : ℝ, ∀ᶠ j in atTop, meanSquare signal 0 (U j) ≤ C

/-- The smooth test limits for each fixed frequency. -/
def SmoothTests (U : ℕ → ℝ) : Prop :=
  ∀ ρ : ZeroZeta, Tested signal (frequency ρ) (coefficient ρ) U

/-- Pass from the smooth tests to formula (2) on a bounded sequence. -/
theorem fourier_from_tests {U : ℕ → ℝ} (hU : Tendsto U atTop atTop)
    (hb : BoundedMeans U) (he : SmoothTests U) : FourierLimits U :=
  fun ρ ↦ hb.elim fun _ h ↦ remove_cutoff signal_localL2 hU h (he ρ)

/-- Square summability along an individual bounded sequence, conditional on
the two analytic steps of Section 2. -/
theorem bounded_sequence {U : ℕ → ℝ} (hU : Tendsto U atTop atTop)
    {C : ℝ} (hb : ∀ᶠ j in atTop, meanSquare signal 0 (U j) ≤ C)
    (p : PoleRestriction)
    (he : RiemannHypothesis → SimpleZeros → SmoothTests U) :
    RiemannHypothesis ∧ SimpleZeros ∧ Summable (fun ρ ↦ ‖coefficient ρ‖ ^ 2) ∧
      (∑' ρ, ‖coefficient ρ‖ ^ 2) ≤ C :=
  let rh := rh_of_pole_restriction p
  let hs := simple_of_pole_restriction rh p
  ⟨rh, hs, square_summable signal_localL2 (zero_left hU) (injective_frequency rh)
    (fourier_from_tests hU ⟨C, hb⟩ (he rh hs)) hb.frequently⟩

private lemma bounded_of_limit {U : ℕ → ℝ} {r : ℝ≥0∞} (hr : r ≠ ∞)
    (ht : Tendsto (fun j ↦ ENNReal.ofReal (meanSquare signal 0 (U j))) atTop (𝓝 r)) :
    BoundedMeans U :=
  let C := r.toReal + 1
  have hC : r < ENNReal.ofReal C :=
    (ENNReal.lt_ofReal_iff_toReal_lt hr).mpr (lt_add_one _)
  ⟨C, (ht.eventually_lt_const hC).mono fun _ h ↦
    (ENNReal.ofReal_le_ofReal_iff (by unfold C; positivity)).mp h.le⟩

private lemma minimizing_sequence
    (hl : liminf (fun X ↦ ENNReal.ofReal (logMean X)) atTop ≠ ∞) :
    ∃ U : ℕ → ℝ, Tendsto U atTop atTop ∧ BoundedMeans U ∧
      Tendsto (fun j ↦ ENNReal.ofReal (meanSquare signal 0 (U j))) atTop
        (𝓝 (liminf (fun X ↦ ENNReal.ofReal (logMean X)) atTop)) :=
  let h := exists_seq_tendsto_liminf (f := atTop) (u := fun X ↦ ENNReal.ofReal (logMean X))
    (by isBoundedDefault) (by isBoundedDefault)
  h.elim fun X ⟨hm, hX⟩ ↦
    let ht := hm.congr' ((hX.eventually (eventually_ge_atTop 1)).mono
      fun _ he ↦ congrArg ENNReal.ofReal (logMean_eq he))
    ⟨Real.log ∘ X, Real.tendsto_log_atTop.comp hX, bounded_of_limit hl ht, ht⟩

/-- A real variable at infinity. The two sequence hypotheses encode the
pole and Fourier extraction steps, required only along bounded sequences. -/
theorem logarithmic_obstruction
    (hp : ∀ U : ℕ → ℝ, Tendsto U atTop atTop → BoundedMeans U → PoleRestriction)
    (he : ∀ U : ℕ → ℝ, Tendsto U atTop atTop → BoundedMeans U →
      RiemannHypothesis → SimpleZeros → SmoothTests U) :
    (∑' ρ, ENNReal.ofReal (‖coefficient ρ‖ ^ 2)) ≤
        liminf (fun X ↦ ENNReal.ofReal (logMean X)) atTop ∧
      (¬ (RiemannHypothesis ∧ SimpleZeros ∧ Summable (fun ρ ↦ ‖coefficient ρ‖ ^ 2)) →
        Tendsto logMean atTop atTop) :=
  if h : liminf (fun X ↦ ENNReal.ofReal (logMean X)) atTop = ∞ then
    ⟨h.symm ▸ le_top, fun _ ↦ ENNReal.tendsto_ofReal_nhds_top.mp
      (tendsto_of_le_liminf_of_limsup_le h.ge le_top)⟩
  else
    (minimizing_sequence h).elim fun U ⟨hU, hb, ht⟩ ↦
      let p := hp U hU hb
      let e := he U hU hb
      hb.elim fun _ hC ↦
        let ho := bounded_sequence hU hC p e
        ⟨(coefficient_sum_le ho.1 hU (fourier_from_tests hU hb (e ho.1 ho.2.1))).trans
            ht.liminf_eq.le,
          fun hn ↦ (hn ⟨ho.1, ho.2.1, ho.2.2.1⟩).elim⟩

section FiniteCase

private lemma norm_distance {h p : ℝ → ℂ} (hh : LocalL2 h) (hp : LocalL2 p)
    {T : ℝ} (hT : 0 < T) :
    dist (√(meanSquare h 0 T)) (√(meanSquare p 0 T)) ≤ √(meanSquare (h - p) 0 T) :=
  have he : meanSquare h 0 T - meanSquare (h - p) 0 T =
      (corr p h 0 T).re + (corr p h 0 T).re - meanSquare p 0 T := by
    simpa only [Complex.ofReal_re, Complex.sub_re, Complex.add_re, Complex.conj_re,
      corr_self] using congrArg Complex.re (captured hh hp 0 T)
  have hcs := (Complex.re_le_norm _).trans (corr_cs hp hh hT)
  have hx := Real.sq_sqrt (mean_nonneg h (x := 0) (y := T) (by simpa))
  have hy := Real.sq_sqrt (mean_nonneg p (x := 0) (y := T) (by simpa))
  Real.le_sqrt_of_sq_le (by
    rw [Real.dist_eq, sq_abs]
    linarith)

/-- The integrand for the exponentially weighted mean in (10). -/
def weightedSquare (f : ℝ → ℂ) (T t : ℝ) : ℝ := Real.exp (-t / T) * ‖f t‖ ^ 2

/-- The exponentially weighted mean on the positive half-line. -/
def abelMean (f : ℝ → ℂ) (T : ℝ) : ℝ :=
  (∫ t in Set.Ioi 0, weightedSquare f T t) / T

private lemma drop_weight {g : ℝ → ℂ} (hg : LocalL2 g) {T : ℝ} (hT : 0 < T)
    (hi : IntegrableOn (weightedSquare g T) (Set.Ioi 0)) :
    meanSquare g 0 T ≤ Real.exp 1 * abelMean g T :=
  have hsub := Set.Ioc_subset_Ioi_self (a := T) (b := 0)
  have hL : MemLp g ((2 : ℕ) : ℝ≥0∞) (volume.restrict (Set.Ioc 0 T)) := by
    simpa using hg 0 T
  have hcmp : ∀ t ∈ Set.Ioc 0 T, ‖g t‖ ^ 2 ≤ Real.exp 1 * weightedSquare g T t :=
    fun t ht ↦
      have h1 : 1 ≤ Real.exp 1 * Real.exp (-t / T) := by
        rw [← Real.exp_add, neg_div, ← sub_eq_add_neg]
        exact Real.one_le_exp (sub_nonneg.mpr ((div_le_one hT).mpr ht.2))
      by simpa only [one_mul, weightedSquare, mul_assoc] using
        mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖g t‖)
  have h₁ := setIntegral_mono_on (hL.integrable_norm_pow two_ne_zero)
    ((hi.mono_set hsub).const_mul (Real.exp 1)) measurableSet_Ioc hcmp
  have h₂ := setIntegral_mono_set (s := Set.Ioc 0 T) hi
    (Eventually.of_forall fun t ↦ mul_nonneg (Real.exp_nonneg _) (sq_nonneg ‖g t‖))
    (Eventually.of_forall fun _ hx ↦ hsub hx)
  by
    rw [integral_const_mul] at h₁
    simpa only [meanSquare, abelMean, sub_zero, mul_div_assoc] using
      div_le_div_of_nonneg_right
        (h₁.trans (mul_le_mul_of_nonneg_left h₂ (Real.exp_nonneg 1))) hT.le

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

private def total : ℝ := ∑' ρ, ‖coefficient ρ‖ ^ 2

private def partialMass (B : Finset ZeroZeta) : ℝ := ∑ ρ ∈ B, ‖coefficient ρ‖ ^ 2

private def tailEstimate (B : Finset ZeroZeta) : ℝ :=
  √(Real.exp 1 * (total - partialMass B)) + dist (√(partialMass B)) (√total)

private lemma tail_vanishes (hs : Summable (fun ρ ↦ ‖coefficient ρ‖ ^ 2)) :
    Tendsto tailEstimate atTop (𝓝 0) :=
  have ht : Tendsto partialMass atTop (𝓝 total) := hs.hasSum
  by simpa only [sub_self, mul_zero, Real.sqrt_zero, dist_self, add_zero] using!
    (((ht.const_sub total).const_mul (Real.exp 1)).sqrt.add
      (ht.sqrt.dist (tendsto_const_nhds (x := √total))))

private def estimate (H : ℝ → ℝ → ℂ) (B : Finset ZeroZeta) (T : ℝ) : ℝ :=
  √(meanSquare (signal - H T) 0 T) +
    √(Real.exp 1 * abelMean (H T - poly frequency coefficient B) T) +
    dist (√(meanSquare (poly frequency coefficient B) 0 T)) (√total)

private lemma estimate_limit (rh : RiemannHypothesis) {H : ℝ → ℝ → ℂ}
    (ha : SmoothedApproximation H) (B : Finset ZeroZeta) (htail : WeightedTail H B) :
    Tendsto (estimate H B) atTop (𝓝 (tailEstimate B)) :=
  have ht : Tendsto (fun T : ℝ ↦ T - 0) atTop atTop := by simpa using! tendsto_id (α := ℝ)
  have hp : Tendsto (fun T ↦ meanSquare (poly frequency coefficient B) 0 T)
      atTop (𝓝 (partialMass B)) :=
    poly_mean_square (a := fun _ ↦ 0) (b := fun T ↦ T) ht (injective_frequency rh) coefficient B
  by simpa only [Real.sqrt_zero, zero_add] using!
    ((ha.2.1.sqrt.add ((htail.2.const_mul (Real.exp 1)).sqrt)).add
      (hp.sqrt.dist (tendsto_const_nhds (x := √total))))

private lemma estimate_bound {H : ℝ → ℝ → ℂ} (ha : SmoothedApproximation H)
    (B : Finset ZeroZeta) (htail : WeightedTail H B) :
    ∀ᶠ T in atTop, dist (√(meanSquare signal 0 T)) (√total) ≤ estimate H B T :=
  let P := poly frequency coefficient B
  have hp : LocalL2 P := poly_L2 frequency coefficient B
  ((eventually_gt_atTop 0).and htail.1).mono fun T ht ↦
    have hd : LocalL2 (H T - P) := fun x y ↦ (ha.1 T x y).sub (hp x y)
    have h₁ := norm_distance signal_localL2 (ha.1 T) ht.1
    have h₂ := (norm_distance (ha.1 T) hp ht.1).trans
      (Real.sqrt_le_sqrt (drop_weight hd ht.1 ht.2))
    (dist_triangle4 _ (√(meanSquare (H T) 0 T)) (√(meanSquare P 0 T)) _).trans
      (add_le_add (add_le_add h₁ h₂) le_rfl)

private lemma root_mean_limit (rh : RiemannHypothesis)
    (hs : Summable (fun ρ ↦ ‖coefficient ρ‖ ^ 2)) {H : ℝ → ℝ → ℂ}
    (ha : SmoothedApproximation H) :
    Tendsto (fun T ↦ √(meanSquare signal 0 T)) atTop (𝓝 (√total)) :=
  Metric.tendsto_nhds.mpr fun _ hε ↦
    (ha.2.2.and_eventually ((tail_vanishes hs).eventually_lt_const hε)).exists.elim
      fun B ⟨ht, hB⟩ ↦
      ((estimate_bound ha B ht).and ((estimate_limit rh ha B ht).eventually_lt_const hB)).mono
        fun _ h ↦ h.1.trans_lt h.2

/-- The last step of Section 4. A single weight `exp (-t/T)` in the approximation
suffices for the exact, unweighted limit in the original variable. -/
theorem finite_logarithmic_limit (rh : RiemannHypothesis)
    (hs : Summable (fun ρ ↦ ‖coefficient ρ‖ ^ 2)) {H : ℝ → ℝ → ℂ}
    (ha : SmoothedApproximation H) :
    Tendsto logMean atTop (𝓝 (∑' ρ, ‖coefficient ρ‖ ^ 2)) :=
  have h₀ : 0 ≤ total := tsum_nonneg fun _ ↦ sq_nonneg _
  have h : Tendsto (fun X ↦ (√(meanSquare signal 0 (Real.log X))) ^ 2) atTop (𝓝 total) := by
    simpa only [Real.sq_sqrt h₀] using!
      ((root_mean_limit rh hs ha).comp Real.tendsto_log_atTop).pow 2
  h.congr' ((eventually_gt_atTop (1 : ℝ)).mono fun X hX ↦ by
    simp only [logMean_eq hX.le, Real.sq_sqrt (mean_nonneg signal
      (x := 0) (y := Real.log X) (by simpa using Real.log_pos hX))])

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
        Conditions ∧ Tendsto logMean atTop (𝓝 (∑' ρ, ‖coefficient ρ‖ ^ 2))) :=
  have hfin (hc : Conditions) := (ha hc).elim fun _ h ↦
    finite_logarithmic_limit hc.1 hc.2.2 h
  have hdiv : ¬ Conditions → Tendsto logMean atTop atTop :=
    (logarithmic_obstruction hp he).2
  ⟨hfin, hdiv, fun _ hx C hb ↦
    have hc : Conditions := not_not.mp fun hn ↦ hb <|
      (((hdiv hn).comp hx).eventually (eventually_gt_atTop C)).mono fun _ h ↦ not_le.mpr h
    ⟨hc, hfin hc⟩⟩

/-- Formula (11) for every fixed finite set of zeros, after the limits in (10)
and the test identities have been supplied. -/
theorem residual_limit (hc : Conditions) {H : ℝ → ℝ → ℂ} (ha : SmoothedApproximation H)
    (he : ∀ U : ℕ → ℝ, Tendsto U atTop atTop → BoundedMeans U → SmoothTests U)
    (B : Finset ZeroZeta) :
    Tendsto (fun T ↦ meanSquare (signal - poly frequency coefficient B) 0 T) atTop
      (𝓝 ((∑' ρ, ‖coefficient ρ‖ ^ 2) - ∑ ρ ∈ B, ‖coefficient ρ‖ ^ 2)) :=
  tendsto_iff_seq_tendsto.mpr fun U hU ↦
    have h₀ : 0 ≤ total := tsum_nonneg fun _ ↦ sq_nonneg _
    have h : Tendsto (fun j ↦ meanSquare signal 0 (U j)) atTop (𝓝 total) :=
      have hm := ((root_mean_limit hc.1 hc.2.2 ha).comp hU).pow 2
      have hv : Tendsto (fun j ↦ (√(meanSquare signal 0 (U j))) ^ 2) atTop (𝓝 total) := by
        simpa only [Real.sq_sqrt h₀] using! hm
      hv.congr' ((hU.eventually (eventually_gt_atTop 0)).mono fun j hj ↦
        Real.sq_sqrt (mean_nonneg signal (x := 0) (y := U j) (by simpa)))
    have hb : BoundedMeans U :=
      ⟨total + 1, (h.eventually_lt_const (lt_add_one _)).mono fun _ hx ↦ hx.le⟩
    have hT : Tendsto (fun j ↦ U j - (fun _ ↦ (0 : ℝ)) j) atTop atTop := by simpa using hU
    have hcoef := fourier_from_tests hU hb (he U hU hb)
    have hd := projection_limit signal_localL2 hT (injective_frequency hc.1) B
      (fun i _ ↦ hcoef i)
    by simpa only [sub_sub_cancel] using! h.sub hd

end FiniteCase

end SquarefreeMean

namespace SquarefreeMean
section Transfer

open Set Metric Bornology Asymptotics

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

private lemma norm_twist (s : ℂ) (t : ℝ) :
    ‖twist s t‖ = Real.exp ((1 / 4 - s.re) * t) := by
  simp [twist, Complex.norm_exp, Complex.mul_re]

private lemma twist_shift (s : ℂ) (t T : ℝ) :
    twist s t * twist s (-T) = twist s (t - T) := by
  simp only [twist, ← Complex.exp_add, ← mul_add, Complex.ofReal_neg, Complex.ofReal_add,
    sub_eq_add_neg]

private lemma twist_deriv (s : ℂ) (t : ℝ) :
    HasDerivAt (fun z ↦ twist z t) (twist s t * (-1 * t)) s :=
  (((hasDerivAt_id' s).const_sub (1 / 4)).mul_const (t : ℂ)).cexp

private lemma twist_le {t : ℝ} (ht : t ∈ Ioc 0 T) {s : ℂ} (hs : 0 < s.re) :
    ‖twist s t‖ ≤ Real.exp (T / 4) :=
  by
    rw [norm_twist, Real.exp_le_exp]
    nlinarith [ht.1, ht.2]

private lemma laplace_diff (hh : LocalL2 h) (T : ℝ) (hs : 0 < s.re) :
    DifferentiableAt ℂ (truncLaplace h T) s :=
  let μ := volume.restrict (Ioc 0 T)
  have hi : Integrable h μ := (hh 0 T).integrable (by norm_num)
  have hm (z : ℂ) : Continuous (twist z) := by unfold twist; fun_prop
  have ht : {z : ℂ | 0 < z.re} ∈ 𝓝 s :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs
  let J (z : ℂ) (t : ℝ) := h t * (twist z t * (-1 * t))
  have hd : ∀ᵐ t ∂μ, ∀ z ∈ {z : ℂ | 0 < z.re}, ‖J z t‖ ≤
      ‖h t‖ * (Real.exp (T / 4) * T) :=
    ae_restrict_of_forall_mem measurableSet_Ioc fun t ht z hz ↦ by
      simp only [J, norm_mul, norm_neg, norm_one, one_mul, Complex.norm_of_nonneg ht.1.le]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (twist_le ht hz) ht.2 ht.1.le
        (Real.exp_pos _).le) (norm_nonneg _)
  (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun z t ↦ h t * twist z t)
    (F' := J) ht (Eventually.of_forall fun z ↦
      hi.aestronglyMeasurable.mul (hm z).aestronglyMeasurable)
    (hi.mul_bdd (hm s).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioc fun _ h ↦ twist_le h hs))
    (hi.aestronglyMeasurable.mul (show Continuous (fun t : ℝ ↦ twist s t * (-1 * t)) by
      unfold twist; fun_prop).aestronglyMeasurable)
    hd (hi.norm.mul_const _)
    (Eventually.of_forall fun t z _ ↦ (twist_deriv z t).const_mul (h t))).2.differentiableAt

private def boundaryError (h : ℝ → ℂ) (D N : ℂ → ℂ) (T : ℝ) (s : ℂ) : ℂ :=
  (N s - D s * truncLaplace h T s) * twist s (-T)

private lemma error_diff (hh : LocalL2 h) (hd : LaplaceData h D N) (T : ℝ) (hs : 0 < s.re) :
    DifferentiableAt ℂ (boundaryError h D N T) s :=
  ((hd.1 s hs).2.sub ((hd.1 s hs).1.mul (laplace_diff hh T hs))).mul
    (twist_deriv s (-T)).differentiableAt

private lemma error_zero_deriv (hh : LocalL2 h) (hd : LaplaceData h D N)
    (T : ℝ) (hs : 0 < s.re) (hz : D s = 0) :
    deriv (boundaryError h D N T) s =
      (deriv N s - deriv D s * truncLaplace h T s + T * N s) * twist s (-T) := by
  have he := (((hd.1 s hs).2.hasDerivAt.sub ((hd.1 s hs).1.hasDerivAt.mul
    (laplace_diff hh T hs).hasDerivAt)).mul (twist_deriv s (-T))).deriv
  rw [show deriv (boundaryError h D N T) s = _ from he, Pi.sub_apply, Pi.mul_apply, hz, Complex.ofReal_neg]
  ring

private lemma error_tail (hd : LaplaceData h D N) (hT : 0 ≤ T)
    {x : ℝ} (hx : 2 ≤ x) :
    boundaryError h D N T x =
      D x * ∫ t in Ioi T, h t * twist x (t - T) :=
  have hi := (hd.2.2 x hx).1
  have he : (∫ t in Ioi (0 : ℝ), h t * twist x t) = truncLaplace h T x +
      ∫ t in Ioi T, h t * twist x t := by
    rw [← Ioc_union_Ioi_eq_Ioi hT, setIntegral_union (Ioc_disjoint_Ioi le_rfl)
      measurableSet_Ioi (hi.mono_set Ioc_subset_Ioi_self)
      (hi.mono_set (Ioi_subset_Ioi hT)), truncLaplace]
  by
    rw [boundaryError, (hd.2.2 x hx).2, he, mul_add, add_sub_cancel_left, mul_assoc,
      ← integral_mul_const]
    simp only [mul_assoc, twist_shift]

private lemma error_real (hd : LaplaceData h D N) (hT : 0 ≤ T)
    (hM : ∀ s : ℂ, 1 / 8 ≤ s.re → ‖D s‖ ≤ M ∧ ‖N s‖ ≤ M) :
    IsBoundedUnder (· ≤ ·) atTop fun x : ℝ ↦ ‖boundaryError h D N T (↑x + 1 / 8)‖ :=
  let B := fun t ↦ ‖h t * twist (↑(2 : ℝ)) t‖ * ‖twist (↑(2 : ℝ)) (-T)‖
  have hi : Integrable B (volume.restrict (Ioi T)) :=
    (((hd.2.2 2 le_rfl).1.mono_set (Ioi_subset_Ioi hT)).norm.mul_const _)
  isBoundedUnder_of_eventually_le (a := M * ∫ t in Ioi T, B t) <|
    (eventually_ge_atTop (2 : ℝ)).mono fun x hx ↦ by
      let y := x + 1 / 8
      have hy : 2 ≤ y := by unfold y; linarith
      have hm := (hM ↑y (by rw [Complex.ofReal_re]; linarith)).1
      rw [show (x : ℂ) + 1 / 8 = ↑y by simp [y], error_tail hd hT hy, norm_mul]
      refine mul_le_mul hm ((norm_integral_le_integral_norm _).trans ?_) (norm_nonneg _)
        ((norm_nonneg _).trans hm)
      refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _) hi ?_
      refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ ?_
      change ‖h t * twist y (t - T)‖ ≤ ‖h t * twist (↑(2 : ℝ)) t‖ * ‖twist (↑(2 : ℝ)) (-T)‖
      rw [← norm_mul, mul_assoc, twist_shift, norm_mul, norm_mul, norm_twist, norm_twist,
        Complex.ofReal_re, Complex.ofReal_re]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (sub_le_sub_left hy _) (sub_nonneg.mpr (le_of_lt ht))))
        (norm_nonneg _)

private lemma error_estimate {B : ℝ} (hh : LocalL2 h) (hT : 0 ≤ T)
    (hM : ‖D s‖ ≤ M ∧ ‖N s‖ ≤ M)
    (hw : ∀ t ∈ Icc 0 T, ‖twist s (t - T)‖ ≤ B) :
    ‖boundaryError h D N T s‖ ≤ M * (1 + ∫ t in Ioc 0 T, ‖h t‖) * B :=
  have hM' := (norm_nonneg _).trans hM.1
  have hi := ((hh 0 T).integrable (by norm_num)).norm.mul_const B
  have hp : ‖truncLaplace h T s * twist s (-T)‖ ≤ (∫ t in Ioc 0 T, ‖h t‖) * B := by
    rw [truncLaplace, ← integral_mul_const, ← integral_mul_const]
    refine (norm_integral_le_integral_norm _).trans <| integral_mono_of_nonneg
      (Eventually.of_forall fun _ ↦ norm_nonneg _) hi ?_
    exact ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ by
      simp only [mul_assoc, twist_shift, norm_mul]
      exact mul_le_mul_of_nonneg_left (hw t (Ioc_subset_Icc_self ht)) (norm_nonneg _)
  have h0 : ‖twist s (-T)‖ ≤ B := by simpa using hw 0 ⟨le_rfl, hT⟩
  by
    rw [boundaryError, sub_mul, mul_assoc]
    apply (norm_sub_le _ _).trans
    rw [norm_mul, norm_mul]
    exact (add_le_add (mul_le_mul hM.2 h0 (norm_nonneg _) hM')
      (mul_le_mul hM.1 hp (norm_nonneg _) hM')).trans_eq (by ring)

private lemma error_growth (hh : LocalL2 h) (hT : 0 ≤ T)
    (hM : ∀ s : ℂ, 1 / 8 ≤ s.re → ‖D s‖ ≤ M ∧ ‖N s‖ ≤ M) :
    (fun z : ℂ ↦ boundaryError h D N T (z + 1 / 8)) =O[cobounded ℂ ⊓ 𝓟 {z | 0 < z.re}]
      (fun z : ℂ ↦ Real.exp (T * ‖z‖ ^ (1 : ℝ))) :=
  IsBigO.of_bound (M * (1 + ∫ t in Ioc 0 T, ‖h t‖)) <|
    eventually_inf_principal.mpr <| Eventually.of_forall fun z (hz : 0 < z.re) ↦ by
      rw [Real.rpow_one, Real.norm_of_nonneg (Real.exp_pos _).le]
      refine error_estimate hh hT (hM _ (by simp [Complex.add_re]; linarith)) fun t ht ↦ ?_
      rw [norm_twist, Real.exp_le_exp, Complex.add_re]
      norm_num
      nlinarith [ht.1, ht.2, Complex.re_le_norm z]

private lemma shifted_energy (hs : s.re = 1 / 8) (hT : 0 ≤ T) :
    (∫ t in Ioc 0 T, ‖twist s (t - T)‖ ^ 2) ≤ 4 :=
  have he (t : ℝ) : ‖twist s (t - T)‖ ^ 2 = Real.exp ((-1 / 4) * (T - t)) := by
    rw [norm_twist, hs, sq, ← Real.exp_add]
    congr 1
    ring
  by
    simp only [he, ← intervalIntegral.integral_of_le hT,
      intervalIntegral.integral_comp_sub_left (fun t ↦ Real.exp ((-1 / 4) * t)) T,
      sub_self, sub_zero, intervalIntegral.integral_comp_mul_left Real.exp
      (by norm_num : (-1 / 4 : ℝ) ≠ 0), integral_exp, smul_eq_mul, mul_zero, Real.exp_zero]
    linarith [Real.exp_pos (-1 / 4 * T)]

private lemma shifted_estimate (hh : LocalL2 h) (hT : 0 < T) {C : ℝ}
    (hb : meanSquare h 0 T ≤ C) (hs : s.re = 1 / 8) :
    ‖truncLaplace h T s * twist s (-T)‖ ≤ √C * √T * 2 :=
  let k := fun t ↦ conj (twist s (t - T))
  have hk : LocalL2 k := fun x y ↦
    MemLp.of_bound
      (show Continuous k by unfold k twist; fun_prop).aestronglyMeasurable
      (Real.exp ((1 / 4 - s.re) * (y - T)))
      (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ by
        change ‖conj (twist s (t - T))‖ ≤ _
        rw [Complex.norm_conj, norm_twist, Real.exp_le_exp]
        exact mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2 _) (by linarith))
  have h₁ : (∫ t in Ioc 0 T, ‖h t‖ ^ 2) ≤ C * T := by
    rw [meanSquare, sub_zero, div_le_iff₀ hT] at hb
    exact hb
  have hc : 0 ≤ C := (mean_nonneg h (x := 0) (y := T) (by simpa)).trans hb
  have h₂ : √(∫ t in Ioc 0 T, ‖k t‖ ^ 2) ≤ 2 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by
      simpa only [k, Complex.norm_conj, show (2 : ℝ) ^ 2 = 4 by norm_num] using
        shifted_energy hs hT.le⟩
  have h₃ : √(∫ t in Ioc 0 T, ‖h t‖ ^ 2) ≤ √C * √T :=
    (Real.sqrt_le_sqrt h₁).trans_eq (Real.sqrt_mul hc T)
  by
    rw [truncLaplace, ← integral_mul_const]
    simpa only [mul_assoc, twist_shift, k, starRingEnd_self_apply] using
      (integral_cs hh hk T).trans (mul_le_mul h₃ h₂ (Real.sqrt_nonneg _) (by positivity))

private lemma error_line (hh : LocalL2 h) (hT : 0 < T) {C : ℝ}
    (hb : meanSquare h 0 T ≤ C) (hs : s.re = 1 / 8)
    (hM : ‖D s‖ ≤ M ∧ ‖N s‖ ≤ M) :
    ‖boundaryError h D N T s‖ ≤ M + M * (√C * √T * 2) :=
  have hm := (norm_nonneg _).trans hM.1
  have ht : ‖twist s (-T)‖ ≤ 1 := by
    rw [norm_twist, Real.exp_le_one_iff, hs]
    linarith
  by
    rw [boundaryError, sub_mul, mul_assoc]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    exact add_le_add ((mul_le_of_le_one_right (norm_nonneg _) ht).trans hM.2)
      (mul_le_mul hM.1 (shifted_estimate hh hT hb hs) (norm_nonneg _) hm)

private lemma error_half_plane (hh : LocalL2 h) (hd : LaplaceData h D N)
    (hM : ∀ s : ℂ, 1 / 8 ≤ s.re → ‖D s‖ ≤ M ∧ ‖N s‖ ≤ M)
    (hT : 0 < T) {C : ℝ} (hb : meanSquare h 0 T ≤ C) (hs : 1 / 8 ≤ s.re) :
    ‖boundaryError h D N T s‖ ≤ M + M * (√C * √T * 2) :=
  let f := fun z : ℂ ↦ boundaryError h D N T (z + 1 / 8)
  have hf : DiffContOnCl ℂ f {z | 0 < z.re} :=
    DifferentiableOn.diffContOnCl <| by
      rw [Complex.closure_setOfPred_lt_re]
      exact fun z (hz : 0 ≤ z.re) ↦
        ((error_diff hh hd T (s := z + 1 / 8) (by simp; linarith)).comp z
          (differentiableAt_id.add_const _)).differentiableWithinAt
  have hi : ∀ x : ℝ, ‖f (x * Complex.I)‖ ≤ M + M * (√C * √T * 2) :=
    fun x ↦ error_line hh hT hb (by simp) (hM _ (by simp))
  by
    simpa only [f, sub_add_cancel] using
      PhragmenLindelof.right_half_plane_of_bounded_on_real (z := s - 1 / 8)
        hf ⟨1, by norm_num, T, error_growth hh hT.le hM⟩ (error_real hd hT.le hM)
        hi (by simp; linarith)

private lemma error_rate {U : ℕ → ℝ} (hu : Tendsto U atTop atTop) (C M : ℝ) :
    Tendsto (fun j ↦ (M + M * (√C * √(U j) * 2)) / U j) atTop (𝓝 0) :=
  have h₁ : Tendsto (fun j ↦ M / U j + M * √C * 2 / √(U j)) atTop (𝓝 0) := by
    simpa only [add_zero] using! (tendsto_const_nhds.div_atTop hu).add
      (tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp hu))
  h₁.congr' <| (hu.eventually (eventually_gt_atTop 0)).mono fun j hj ↦ by
    have hs := Real.sqrt_pos.mpr hj
    field_simp
    linear_combination -M * √C * 2 * (Real.sq_sqrt hj.le)

private lemma error_deriv_le (hh : LocalL2 h) (hd : LaplaceData h D N)
    (hM : ∀ s : ℂ, 1 / 8 ≤ s.re → ‖D s‖ ≤ M ∧ ‖N s‖ ≤ M)
    (hT : 0 < T) {C : ℝ} (hb : meanSquare h 0 T ≤ C) (hs : 1 / 4 ≤ s.re) :
    ‖deriv (boundaryError h D N T) s‖ ≤ (M + M * (√C * √T * 2)) / (1 / 8) :=
  have hball : closedBall s (1 / 8) ⊆ {z : ℂ | 1 / 8 ≤ z.re} :=
    fun z hz ↦
      have hp : (s - z).re ≤ 1 / 8 :=
        (Complex.re_le_norm _).trans (by rw [← dist_eq_norm, dist_comm]; exact hz)
      by rw [Complex.sub_re] at hp; exact (by change 1 / 8 ≤ z.re; linarith)
  have hf : DifferentiableOn ℂ (boundaryError h D N T) {z : ℂ | 1 / 8 ≤ z.re} :=
    fun _ hz ↦ (error_diff hh hd T (lt_of_lt_of_le (by norm_num) hz)).differentiableWithinAt
  Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num)
    (hf.diffContOnCl_ball hball) fun _ hz ↦
    error_half_plane hh hd hM hT hb (hball (sphere_subset_closedBall hz))

private lemma pole_line (hh : LocalL2 h) (hd : LaplaceData h D N)
    {U : ℕ → ℝ} (hu : Tendsto U atTop atTop)
    {C : ℝ} (hb : ∀ᶠ j in atTop, meanSquare h 0 (U j) ≤ C)
    (hs : 1 / 4 ≤ s.re) (hz : D s = 0) (hn : N s ≠ 0) : s.re = 1 / 4 :=
  hd.2.1.elim fun M hM ↦
    have hp : ‖N s‖ * (s.re - 1 / 4) ≤ 0 :=
      ge_of_tendsto (error_rate hu C M) <|
        (hb.and (hu.eventually (eventually_gt_atTop 0))).mono fun j hj ↦ by
          have h := error_half_plane hh hd hM.2 hj.2 hj.1 (s := s) (by linarith)
          rw [boundaryError, hz, zero_mul, sub_zero, norm_mul, norm_twist] at h
          rw [le_div_iff₀ hj.2, mul_assoc]
          exact (mul_le_mul_of_nonneg_left (by
            linarith [Real.add_one_le_exp ((1 / 4 - s.re) * -U j)]) (norm_nonneg _)).trans h
    le_antisymm (sub_nonpos.mp (nonpos_of_mul_nonpos_right hp (norm_pos_iff.mpr hn))) hs

private lemma pole_coeff (hh : LocalL2 h) (hd : LaplaceData h D N)
    {U : ℕ → ℝ} (hu : Tendsto U atTop atTop)
    {C : ℝ} (hb : ∀ᶠ j in atTop, meanSquare h 0 (U j) ≤ C)
    (hs : s.re = 1 / 4) (hz : D s = 0) :
    Tendsto (fun j ↦ deriv D s * (truncLaplace h (U j) s / U j)) atTop (𝓝 (N s)) :=
  hd.2.1.elim fun M hM ↦
    have ha : Tendsto (fun j ↦
        (deriv N s - deriv D s * truncLaplace h (U j) s + U j * N s) / U j)
        atTop (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr <| squeeze_zero'
        (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
        (show Tendsto (fun j ↦ (M + M * (√C * √(U j) * 2)) / U j / (1 / 8))
          atTop (𝓝 0) by simpa only [zero_div] using! (error_rate hu C M).div_const (1 / 8))
      filter_upwards [hb, hu.eventually (eventually_gt_atTop 0)] with j hj ht
      have he := error_deriv_le hh hd hM.2 ht hj hs.ge
      rw [error_zero_deriv hh hd _ (by linarith) hz, norm_mul, norm_twist, hs,
        sub_self, zero_mul, Real.exp_zero, mul_one] at he
      rw [norm_div, Complex.norm_of_nonneg ht.le, div_right_comm _ (U j)]
      exact div_le_div_of_nonneg_right he ht.le
    have hn : Tendsto (fun j ↦ deriv N s / (U j : ℂ)) atTop (𝓝 0) := by
      simpa only [Function.comp_apply, div_eq_mul_inv, Complex.ofReal_inv, Complex.ofReal_zero, mul_zero] using!
        (tendsto_ofReal_iff.mpr (tendsto_inv_atTop_zero.comp hu)).const_mul (deriv N s)
    by
      have hh' := (hn.add_const (N s)).sub ha
      simp only [zero_add, sub_zero] at hh'
      exact hh'.congr' <| (hu.eventually (eventually_gt_atTop 0)).mono fun j hj ↦ by
        have hU := Complex.ofReal_ne_zero.mpr hj.ne'
        field_simp
        ring

private lemma trunc_corr {s : ℂ} (hs : s.re = 1 / 4) (h : ℝ → ℂ) (T : ℝ) :
    truncLaplace h T s / T = corr h (wave s.im) 0 T :=
  have he : (1 / 4 : ℂ) - s = conj (s.im * Complex.I) := by
    apply Complex.ext <;> simp [hs]
  by simp only [truncLaplace, twist, corr, sub_zero, wave, he, ← Complex.exp_conj, map_mul,
    Complex.conj_ofReal]

/-- An uncancelled zero is simple and lies on the boundary, with the full
Fourier coefficient along the given sequence. No global bound on means is needed. -/
theorem laplace_pole_and_coefficient (hh : LocalL2 h) (hd : LaplaceData h D N)
    {U : ℕ → ℝ} (hu : Tendsto U atTop atTop)
    {C : ℝ} (hb : ∀ᶠ j in atTop, meanSquare h 0 (U j) ≤ C)
    (hs : 1 / 4 ≤ s.re) (hz : D s = 0) (hn : N s ≠ 0) :
    s.re = 1 / 4 ∧ deriv D s ≠ 0 ∧
      Tendsto (fun j ↦ corr h (wave s.im) 0 (U j)) atTop (𝓝 (N s / deriv D s)) :=
  have he := pole_line hh hd hu hb hs hz hn
  have hl := pole_coeff hh hd hu hb he hz
  have hn' : deriv D s ≠ 0 := fun h0 ↦
    hn <| tendsto_nhds_unique hl (by simp only [h0, zero_mul]; exact tendsto_const_nhds)
  ⟨he, hn', by simpa only [mul_div_cancel_left₀ _ hn', trunc_corr he] using!
    hl.div_const (deriv D s)⟩

end Transfer

end SquarefreeMean

namespace SquarefreeMean
section Arithmetic

open Set Metric Bornology Asymptotics

/-- Coefficients of the squarefree Dirichlet series. -/
def squareIndicator (n : ℕ) : ℂ := if Squarefree n then 1 else 0

private lemma card_le (n : ℕ) : ((Finset.Icc 1 n).filter Squarefree).card ≤ n := by
  simpa [Nat.card_Icc] using (Finset.card_filter_le (Finset.Icc 1 n) Squarefree)

private lemma count_le {x : ℝ} (hx : 0 ≤ x) : count x ≤ x :=
  (Nat.cast_le.mpr (card_le _)).trans (Nat.floor_le hx)

private lemma indicator_bound :
    (fun n ↦ ∑ k ∈ Finset.Icc 1 n, ‖squareIndicator k‖) =O[atTop]
      (fun n ↦ (n : ℝ) ^ (1 : ℝ)) :=
  isBigO_of_le _ fun n ↦ by
    have he (k : ℕ) : ‖squareIndicator k‖ = if Squarefree k then (1 : ℝ) else 0 := by
      unfold squareIndicator
      split <;> simp
    simp only [he, Finset.sum_boole, Real.rpow_one, Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact Nat.cast_le.mpr (card_le _)

private lemma sq_part_unique {m m' n n' : ℕ} (hm : m ≠ 0) (hm' : m' ≠ 0)
    (hn : Squarefree n) (hn' : Squarefree n') (he : m ^ 2 * n = m' ^ 2 * n') :
    m = m' ∧ n = n' :=
  have he' : m = m' :=
    Nat.eq_of_factorization_eq hm hm' fun p ↦ by
      have hp := congrArg (fun k : ℕ ↦ k.factorization p) he
      simp only [Nat.factorization_mul (pow_ne_zero 2 hm) hn.ne_zero,
        Nat.factorization_mul (pow_ne_zero 2 hm') hn'.ne_zero, Nat.factorization_pow,
        Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at hp
      have h₁ := hn.natFactorization_le_one p
      have h₂ := hn'.natFactorization_le_one p
      omega
  ⟨he', mul_left_cancel₀ (pow_ne_zero 2 hm) (by simpa only [← he'] using he)⟩

private def pairedTerm (s : ℂ) (p : ℕ × ℕ) : ℂ :=
  LSeries.term 1 (2 * s) p.1 * LSeries.term squareIndicator s p.2

private lemma pair_support {s : ℂ} (p : ℕ × ℕ) :
    p ∈ Function.support (pairedTerm s) ↔ p.1 ≠ 0 ∧ Squarefree p.2 := by
  change pairedTerm s p ≠ 0 ↔ _
  by_cases h : p.1 = 0
  · simp [pairedTerm, LSeries.term_def, h]
  by_cases hn : Squarefree p.2
  · have hu : (p.1 : ℂ) ^ (2 * s) ≠ 0 :=
      Complex.cpow_ne_zero_iff.mpr (Or.inl (Nat.cast_ne_zero.mpr h))
    have hv : (p.2 : ℂ) ^ s ≠ 0 :=
      Complex.cpow_ne_zero_iff.mpr (Or.inl (Nat.cast_ne_zero.mpr hn.ne_zero))
    simp [pairedTerm, h, hn.ne_zero, squareIndicator, hn, hu, hv]
  · simp [pairedTerm, LSeries.term_def, squareIndicator, hn]

private lemma paired_term_eq {s : ℂ} {p : ℕ × ℕ} (hp : p ∈ Function.support (pairedTerm s)) :
    LSeries.term 1 s (p.1 ^ 2 * p.2) = pairedTerm s p :=
  have h := (pair_support p).mp hp
  have hm := mul_ne_zero (pow_ne_zero 2 h.1) h.2.ne_zero
  have hcp : (p.1 : ℂ) ^ (2 * s) = ((p.1 : ℂ) ^ (2 : ℕ)) ^ s := by
    simpa using Complex.natCast_cpow_natCast_mul p.1 2 s
  by
    rw [pairedTerm, LSeries.term_of_ne_zero hm, LSeries.term_of_ne_zero h.1,
      LSeries.term_of_ne_zero h.2.ne_zero, Nat.cast_mul, Complex.natCast_mul_natCast_cpow,
      Nat.cast_pow, squareIndicator, ite_eq_left h.2, hcp, Pi.one_apply, Pi.one_apply,
      div_mul_div_comm, one_mul]

/-- The absolutely convergent Dirichlet product follows by reindexing with the
unique decomposition into a square and a squarefree factor. -/
theorem squarefree_dirichlet_product {s : ℂ} (hs : 1 < s.re) :
    riemannZeta (2 * s) * LSeries squareIndicator s = riemannZeta s :=
  have h₂ : 1 < (2 * s).re := by simp; linarith
  have h₁ : Summable (LSeries.term 1 (2 * s)) := LSeriesSummable_one_iff.mpr h₂
  have hi : Summable (LSeries.term squareIndicator s) :=
    LSeriesSummable_of_sum_norm_bigO indicator_bound zero_le_one hs
  let i := fun p : Function.support (pairedTerm s) ↦ p.val.1 ^ 2 * p.val.2
  have hin : Function.Injective i := fun p q he ↦
    have hp := (pair_support p.val).mp p.property
    have hq := (pair_support q.val).mp q.property
    have h := sq_part_unique hp.1 hq.1 hp.2 hq.2 he
    Subtype.ext (Prod.ext h.1 h.2)
  have hr : Function.support (LSeries.term 1 s) ⊆ range i := fun n hn ↦
    (exists_sq_mul_squarefree n).elim fun a hh ↦ hh.elim fun b hb ↦
      have hn' : n ≠ 0 := fun h ↦ hn (by simp [h, LSeries.term_def])
      have ha : a ≠ 0 := fun h ↦ hn' (by rw [← hb.1, h]; simp)
      ⟨⟨(a, b), (pair_support _).mpr ⟨ha, hb.2⟩⟩, hb.1⟩
  by
    rw [← LSeries_one_eq_riemannZeta hs, ← LSeries_one_eq_riemannZeta h₂]
    exact (tsum_mul_tsum_of_summable_norm h₁.norm hi.norm).trans
      (tsum_eq_tsum_of_ne_zero_bij i hin hr fun p ↦ paired_term_eq p.property).symm

private lemma count_mellin {s : ℂ} (hs : 1 < s.re) :
    LSeries squareIndicator s = s *
      ∫ x in Ioi (1 : ℝ), (count x : ℂ) * (x : ℂ) ^ (-(s + 1)) := by
  simpa only [squareIndicator, count, Finset.sum_boole, Complex.ofReal_natCast] using
    LSeries_eq_mul_integral' squareIndicator zero_le_one hs indicator_bound

private def countExp (s : ℂ) (t : ℝ) : ℂ :=
  (count (Real.exp t) : ℂ) * Complex.exp (-s * t)

private lemma countExp_integrable {s : ℂ} (hs : 1 < s.re) :
    IntegrableOn (countExp s) (Ioi 0) :=
  have hm : Measurable (fun t ↦ (count (Real.exp t) : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp (count_mono.comp Real.exp_monotone).measurable
  have hme : Continuous (fun t : ℝ ↦ Complex.exp (-s * t)) := by fun_prop
  (integrableOn_exp_mul_Ioi (a := 1 - s.re) (by linarith) 0).mono'
    (hm.mul hme.measurable).aestronglyMeasurable <| Eventually.of_forall fun t ↦ by
      change ‖countExp s t‖ ≤ _
      rw [countExp, norm_mul, Complex.norm_of_nonneg (by unfold count; positivity),
        Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
        sub_zero, Complex.neg_re]
      exact (mul_le_mul_of_nonneg_right (count_le (Real.exp_pos t).le)
        (Real.exp_pos _).le).trans_eq (by rw [← Real.exp_add]; congr 1; ring)

private lemma mellin_to_laplace (s : ℂ) (t : ℝ) :
    Real.exp t • ((count (Real.exp t) : ℂ) * (Real.exp t : ℂ) ^ (-(s + 1))) =
      countExp s t := by
  have hn := Complex.ofReal_ne_zero.mpr (Real.exp_pos t).ne'
  rw [Complex.real_smul, Complex.cpow_def_of_ne_zero hn,
    ← Complex.ofReal_log (Real.exp_pos t).le, Real.log_exp, countExp,
    Complex.ofReal_exp, mul_left_comm, ← Complex.exp_add]
  congr 2
  ring

private lemma count_laplace {s : ℂ} (hs : 1 < s.re) :
    LSeries squareIndicator s = s * ∫ t in Ioi 0, countExp s t :=
  have h := integral_image_eq_integral_deriv_smul_of_monotoneOn
    (s := Ioi (0 : ℝ)) (f' := Real.exp) measurableSet_Ioi
    (fun t _ ↦ (Real.hasDerivAt_exp t).hasDerivWithinAt)
    (Real.exp_monotone.monotoneOn _)
    (fun x ↦ (count x : ℂ) * (x : ℂ) ^ (-(s + 1)))
  by
    simp only [Real.image_exp_Ioi, Real.exp_zero, mellin_to_laplace] at h
    exact (count_mellin hs).trans (congrArg (s * ·) h)

/-- The meromorphic expression in the unshifted variable. -/
def corrected (s : ℂ) : ℂ := transform s - (riemannZeta 2)⁻¹ / (s - 1)

private lemma signal_split (s : ℂ) (t : ℝ) :
    signal t * twist s t = countExp s t - (riemannZeta 2)⁻¹ * Complex.exp ((1 - s) * t) := by
  rw [signal, error, twist, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_mul,
    density_eq, Complex.ofReal_exp, Complex.ofReal_exp, Complex.ofReal_div,
    Complex.ofReal_neg, Complex.ofReal_ofNat, countExp, mul_comm (Complex.exp _) _,
    mul_assoc, ← Complex.exp_add]
  rw [show -(t : ℂ) / 4 + (1 / 4 - s) * t = -s * t by ring, sub_mul,
    mul_assoc, ← Complex.exp_add, show (t : ℂ) + -s * t = (1 - s) * t by ring]

/-- The actual squarefree signal has the required Laplace transform in the
whole half-plane of absolute convergence of the counting series. -/
theorem signal_laplace {s : ℂ} (hs : 1 < s.re) :
    IntegrableOn (fun t ↦ signal t * twist s t) (Ioi 0) ∧
      (∫ t in Ioi 0, signal t * twist s t) = corrected s :=
  have h₀ : s ≠ 0 := fun h ↦ by norm_num [h] at hs
  have h₂ : riemannZeta (2 * s) ≠ 0 := riemannZeta_ne_zero_of_one_le_re (by simp; linarith)
  have hn : (1 - s).re < 0 := by simp; linarith
  have hc := countExp_integrable hs
  have hi := (integrableOn_exp_mul_complex_Ioi hn 0).const_mul (riemannZeta 2)⁻¹
  have he : (∫ t in Ioi 0, countExp s t) = transform s := by
    rw [transform, ← squarefree_dirichlet_product hs, count_laplace hs]
    field_simp
  by
    simp only [signal_split]
    refine ⟨hc.sub hi, ?_⟩
    rw [integral_sub hc hi, integral_const_mul, integral_exp_mul_complex_Ioi hn, he, corrected,
      Complex.ofReal_zero, mul_zero, Complex.exp_zero, show 1 - s = -(s - 1) by ring,
      neg_div_neg_eq, ← mul_div_assoc, mul_one]

end Arithmetic

end SquarefreeMean

namespace SquarefreeMean
section Regular

open Set Metric Bornology Asymptotics

/-- A bounded normalization of the pole-removed zeta function on right half-planes. -/
def zetaScale (s : ℂ) : ℂ := riemannZeta₁ s / s ^ 2

/-- The regularized denominator of the squarefree transform. -/
def regularDen (s : ℂ) : ℂ := (1 - s⁻¹) * (4 * zetaScale (2 * s))

/-- Its numerator after the same regularization. -/
def regularNum (s : ℂ) : ℂ :=
  s⁻¹ * ((2 - s⁻¹) * zetaScale s - (riemannZeta 2)⁻¹ * (4 * zetaScale (2 * s)))

private lemma regular_diff_pair (s : ℂ) (hs : 0 < s.re) :
    DifferentiableAt ℂ regularDen s ∧ DifferentiableAt ℂ regularNum s :=
  have hz : s ≠ 0 := fun he ↦ by simp [he] at hs
  have hx : DifferentiableAt ℂ (fun z ↦ z⁻¹) s := differentiableAt_id.inv hz
  have hi : DifferentiableAt ℂ zetaScale s :=
    (differentiable_riemannZeta₁ s).div (differentiableAt_id.pow 2) (pow_ne_zero _ hz)
  have h₂ : DifferentiableAt ℂ zetaScale (2 * s) :=
    (differentiable_riemannZeta₁ _).div (differentiableAt_id.pow 2)
      (pow_ne_zero _ (mul_ne_zero two_ne_zero hz))
  have ht : DifferentiableAt ℂ (fun z ↦ 4 * zetaScale (2 * z)) s :=
    (h₂.comp s (differentiableAt_id.const_mul 2)).const_mul 4
  ⟨(hx.const_sub 1).mul ht,
    hx.mul (((hx.const_sub 2).mul hi).sub (ht.const_mul (riemannZeta 2)⁻¹))⟩

private lemma fraction_uniform {s : ℂ} (hs : 1 / 8 ≤ s.re) :
    ‖mellin fraction (-s)‖ ≤ 8 :=
  have hneg : (-9 / 8 : ℝ) < -1 := by norm_num
  have hi := integrableOn_Ioi_rpow_of_lt hneg zero_lt_one
  have hb : ∀ t ∈ Ioi (1 : ℝ), ‖weightedFrac s t‖ ≤ t ^ (-9 / 8 : ℝ) :=
    fun t ht ↦ by
      rw [weightedFrac, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans ht)]
      refine (mul_le_of_le_one_right (Real.rpow_nonneg (zero_lt_one.trans ht).le _)
        (fraction_bound t)).trans (Real.rpow_le_rpow_of_exponent_le (le_of_lt ht) ?_)
      rw [Complex.sub_re, Complex.one_re, Complex.neg_re]
      linarith
  by
    rw [fraction_int]
    refine (norm_integral_le_of_norm_le hi
      (ae_restrict_of_forall_mem measurableSet_Ioi hb)).trans_eq ?_
    rw [integral_Ioi_rpow_of_lt hneg zero_lt_one, Real.one_rpow]
    norm_num

private lemma scale_inv {s : ℂ} (hs : 1 / 8 ≤ s.re) : ‖s⁻¹‖ ≤ 8 := by
  rw [norm_inv]
  exact inv_le_of_inv_le₀ (by norm_num)
    (by rw [← one_div]; exact hs.trans (Complex.re_le_norm _))

private lemma scale_bound {s : ℂ} (hs : 1 / 8 ≤ s.re) : ‖zetaScale s‖ ≤ 80 :=
  have hp : 0 < s.re := by linarith
  have hn : s ≠ 0 := fun he ↦ by simp [he] at hp
  have he : zetaScale s = s⁻¹ - (1 - s⁻¹) * mellin fraction (-s) := by
    rw [zetaScale, regular_continuation hp, regular]
    field_simp
  have h₁ : ‖1 - s⁻¹‖ ≤ 9 :=
    (norm_sub_le _ _).trans (by rw [norm_one]; linarith [scale_inv hs])
  by
    rw [he]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul]
    exact (add_le_add (scale_inv hs) (mul_le_mul h₁ (fraction_uniform hs)
      (norm_nonneg _) (by norm_num))).trans (by norm_num)

private lemma regular_pair_bound (s : ℂ) (hs : 1 / 8 ≤ s.re) :
    ‖regularDen s‖ ≤ 6400 + 2560 * ‖(riemannZeta 2)⁻¹‖ ∧
    ‖regularNum s‖ ≤ 6400 + 2560 * ‖(riemannZeta 2)⁻¹‖ :=
  have h₁ : ‖1 - s⁻¹‖ ≤ 9 :=
    (norm_sub_le _ _).trans (by rw [norm_one]; linarith [scale_inv hs])
  have h₂ : ‖2 - s⁻¹‖ ≤ 10 :=
    (norm_sub_le _ _).trans (by rw [Complex.norm_ofNat]; linarith [scale_inv hs])
  have h₃ : ‖4 * zetaScale (2 * s)‖ ≤ 320 := by
    rw [norm_mul, Complex.norm_ofNat]
    linarith [scale_bound (s := 2 * s) (by simp; linarith)]
  have h₄ : ‖(2 - s⁻¹) * zetaScale s‖ ≤ 800 := by
    rw [norm_mul]
    exact (mul_le_mul h₂ (scale_bound hs) (norm_nonneg _) (by norm_num)).trans (by norm_num)
  have h₅ : ‖(riemannZeta 2)⁻¹ * (4 * zetaScale (2 * s))‖ ≤ ‖(riemannZeta 2)⁻¹‖ * 320 := by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left h₃ (norm_nonneg _)
  by
    constructor
    · rw [regularDen, norm_mul]
      exact (mul_le_mul h₁ h₃ (norm_nonneg _) (by norm_num)).trans
        (by linarith [norm_nonneg (riemannZeta 2)⁻¹])
    · rw [regularNum, norm_mul]
      exact (mul_le_mul (scale_inv hs) ((norm_sub_le _ _).trans (add_le_add h₄ h₅))
        (norm_nonneg _) (by norm_num)).trans_eq (by ring)

private def regularFactor (s : ℂ) : ℂ := (1 - s⁻¹) * (2 * s - 1) / s ^ 2

private lemma scale_eq {s : ℂ} (hs : s ≠ 1) :
    zetaScale s = (s - 1) * riemannZeta s / s ^ 2 := by
  rw [zetaScale, riemannZeta_eq_inv_sub_mul hs, mul_inv_cancel_left₀ (sub_ne_zero.mpr hs)]

private lemma regularDen_eq {s : ℂ} (hs : 2 * s ≠ 1) :
    regularDen s = regularFactor s * riemannZeta (2 * s) := by
  rw [regularDen, scale_eq hs, regularFactor, mul_pow]
  ring

private lemma regularNum_eq {s : ℂ} (h0 : s ≠ 0) (h1 : s ≠ 1) (h2 : 2 * s ≠ 1) :
    regularNum s = regularFactor s * riemannZeta s / s -
      (riemannZeta 2)⁻¹ * regularDen s / (s - 1) := by
  rw [regularNum, scale_eq h1, scale_eq h2, regularDen_eq h2, regularFactor]
  have hh := sub_ne_zero.mpr h1
  field_simp
  ring

/-- This verifies the analytic hypotheses of the pole theorem for the
squarefree counting function, using the elementary fractional-part transform. -/
theorem squarefree_laplace_data : LaplaceData signal regularDen regularNum :=
  ⟨regular_diff_pair, ⟨6400 + 2560 * ‖(riemannZeta 2)⁻¹‖, by positivity, regular_pair_bound⟩,
    fun x hx ↦
      have h₀ : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
      have h₁ : (x : ℂ) ≠ 1 := Complex.ofReal_ne_one.mpr (by linarith)
      have h₂ : 2 * (x : ℂ) ≠ 1 := fun e ↦ by
        have h := congrArg Complex.re e
        simp at h
        linarith
      have hn : riemannZeta (2 * (x : ℂ)) ≠ 0 :=
        riemannZeta_ne_zero_of_one_le_re (by simp; linarith)
      have hl := signal_laplace (s := x) (by simp; linarith)
      ⟨hl.1, by
        rw [hl.2, corrected, transform, regularNum_eq h₀ h₁ h₂, regularDen_eq h₂]
        rw [mul_sub]
        congr 1
        · rw [← mul_div_assoc, mul_right_comm (regularFactor _), mul_div_mul_right _ _ hn]
        · ring⟩⟩

private lemma regularDen_deriv {s : ℂ} (h0 : s ≠ 0) (h2 : 2 * s ≠ 1)
    (hz : riemannZeta (2 * s) = 0) :
    deriv regularDen s = regularFactor s * (2 * deriv riemannZeta (2 * s)) :=
  have hf : DifferentiableAt ℂ regularFactor s := by
    unfold regularFactor
    fun_prop (disch := positivity)
  have ht : DifferentiableAt ℂ (fun z ↦ riemannZeta (2 * z)) s :=
    (differentiableAt_riemannZeta h2).comp s (differentiableAt_id.const_mul 2)
  have he : regularDen =ᶠ[𝓝 s] (fun z ↦ regularFactor z * riemannZeta (2 * z)) :=
    (((continuous_const.mul continuous_id').tendsto s).eventually
      (eventually_ne_nhds h2)).mono fun _ h ↦ regularDen_eq h
  by
    rw [(hf.hasDerivAt.mul ht.hasDerivAt |>.congr_of_eventuallyEq he).deriv,
      deriv_comp_mul_left, smul_eq_mul, hz, mul_zero, zero_add]

private lemma at_zero {z : ℂ} (hz : riemannZeta z = 0) (hr : 1 / 2 ≤ z.re)
    (hn : riemannZeta (z / 2) ≠ 0) :
    regularDen (z / 2) = 0 ∧ regularNum (z / 2) ≠ 0 ∧
      (deriv regularDen (z / 2) ≠ 0 → deriv riemannZeta z ≠ 0 ∧
        regularNum (z / 2) / deriv regularDen (z / 2) =
          riemannZeta (z / 2) / (z * deriv riemannZeta z)) :=
  have h₀ : z ≠ 0 := fun e ↦ by rw [e, Complex.zero_re] at hr; norm_num at hr
  have h0 := div_ne_zero h₀ (two_ne_zero (α := ℂ))
  have h1 : z / 2 ≠ 1 := fun e ↦ by
    have h := congrArg Complex.re e
    rw [Complex.div_ofNat_re, Complex.one_re] at h
    linarith [below_one hz]
  have h2 : 2 * (z / 2) ≠ 1 := fun e ↦ by
    rw [mul_div_cancel₀ _ two_ne_zero] at e
    exact riemannZeta_one_ne_zero (e ▸ hz)
  have hm : regularFactor (z / 2) ≠ 0 :=
    div_ne_zero (mul_ne_zero (sub_ne_zero.mpr (Ne.symm (inv_ne_one.mpr h1)))
      (sub_ne_zero.mpr h2)) (pow_ne_zero _ h0)
  have he : riemannZeta (2 * (z / 2)) = 0 := by rwa [mul_div_cancel₀ _ two_ne_zero]
  have hd : regularDen (z / 2) = 0 := by rw [regularDen_eq h2, he, mul_zero]
  have hnum : regularNum (z / 2) = regularFactor (z / 2) * riemannZeta (z / 2) / (z / 2) := by
    rw [regularNum_eq h0 h1 h2, hd, mul_zero, zero_div, sub_zero]
  ⟨hd, hnum.symm ▸ div_ne_zero (mul_ne_zero hm hn) h0, fun h ↦ by
    rw [regularDen_deriv h0 h2 he, mul_div_cancel₀ _ two_ne_zero] at h ⊢
    have hh : deriv riemannZeta z ≠ 0 := fun e ↦ h (by rw [e, mul_zero, mul_zero])
    refine ⟨hh, ?_⟩
    rw [hnum]
    field_simp⟩

/-- A sequence of bounded means now forces the pole restriction directly. -/
theorem poles_from_means {U : ℕ → ℝ} (hu : Tendsto U atTop atTop)
    (hb : BoundedMeans U) : PoleRestriction :=
  hb.elim fun _ h ↦ fun z hz hr hn ↦
    have he := at_zero hz hr hn
    have hl := laplace_pole_and_coefficient signal_localL2 squarefree_laplace_data hu h
      (s := z / 2) (by rw [Complex.div_ofNat_re]; linarith) he.1 he.2.1
    ⟨by have ht := hl.1; rw [Complex.div_ofNat_re] at ht; linarith,
      (he.2.2 hl.2.1).1⟩

/-- Direct extraction of (2) from the same bound, without a smooth test assumption. -/
theorem fourier_from_means {U : ℕ → ℝ} (hu : Tendsto U atTop atTop)
    (hb : BoundedMeans U) : FourierLimits U :=
  let rh := rh_of_pole_restriction (poles_from_means hu hb)
  hb.elim fun _ h ↦ fun ρ ↦
    have he := at_zero ρ.property.1 (critical rh ρ).ge (numerator_nonzero rh ρ)
    have hl := laplace_pole_and_coefficient signal_localL2 squarefree_laplace_data hu h
      (s := ρ.val / 2) (by rw [Complex.div_ofNat_re, critical rh]; norm_num) he.1 he.2.1
    by simpa only [Complex.div_ofNat_im, (he.2.2 hl.2.1).2, frequency, coefficient] using hl.2.2

/-- The three necessary conditions and sharp mass bound on a single sequence. -/
theorem conditions_from_means {U : ℕ → ℝ} (hu : Tendsto U atTop atTop)
    {C : ℝ} (hb : ∀ᶠ j in atTop, meanSquare signal 0 (U j) ≤ C) :
    Conditions ∧ (∑' ρ, ‖coefficient ρ‖ ^ 2) ≤ C :=
  let hp := poles_from_means hu ⟨C, hb⟩
  let rh := rh_of_pole_restriction hp
  let hs := simple_of_pole_restriction rh hp
  have h := square_summable signal_localL2 (zero_left hu) (injective_frequency rh)
    (fourier_from_means hu ⟨C, hb⟩) hb.frequently
  ⟨⟨rh, hs, h.1⟩, h.2⟩

/-- The lower bound and infinite alternative of Theorem 1 for the actual count. -/
theorem squarefree_obstruction :
    (∑' ρ, ENNReal.ofReal (‖coefficient ρ‖ ^ 2)) ≤
        liminf (fun X ↦ ENNReal.ofReal (logMean X)) atTop ∧
      (¬ Conditions → Tendsto logMean atTop atTop) :=
  if h : liminf (fun X ↦ ENNReal.ofReal (logMean X)) atTop = ∞ then
    ⟨h.symm ▸ le_top, fun _ ↦ ENNReal.tendsto_ofReal_nhds_top.mp
      (tendsto_of_le_liminf_of_limsup_le h.ge le_top)⟩
  else
    (minimizing_sequence h).elim fun U ⟨hU, hb, ht⟩ ↦
      hb.elim fun _ hC ↦
        have hc := (conditions_from_means hU hC).1
        ⟨(coefficient_sum_le hc.1 hU (fourier_from_means hU hb)).trans ht.liminf_eq.le,
          fun hn ↦ (hn hc).elim⟩

end Regular

end SquarefreeMean

namespace SquarefreeMean
section Abel

open Set Metric Bornology Asymptotics

/-- Normalized exponentially weighted Fourier correlation. -/
def abelCorr (f g : ℝ → ℂ) (T : ℝ) : ℂ :=
  (∫ t in Ioi 0, f t * conj (g t) * ↑(Real.exp (-t / T))) / T

def damp (f : ℝ → ℂ) (T t : ℝ) : ℂ := f t * ↑(Real.exp ((-t / T) / 2))

/-- Finite energy for the weight used in (9). -/
def AbelL2 (f : ℝ → ℂ) (T : ℝ) : Prop :=
  MemLp (damp f T) 2 (volume.restrict (Ioi 0))

variable {f g k : ℝ → ℂ} {T : ℝ} {ι : Type*} {ω : ι → ℝ} {c : ι → ℂ}

private lemma damp_sq (f : ℝ → ℂ) (T t : ℝ) :
    ‖damp f T t‖ ^ 2 = weightedSquare f T t := by
  rw [damp, norm_mul, Complex.norm_of_nonneg (Real.exp_pos _).le, mul_pow, sq (Real.exp _),
    ← Real.exp_add, add_halves, weightedSquare, mul_comm]

private lemma abel_integrable (hf : AbelL2 f T) : IntegrableOn (weightedSquare f T) (Ioi 0) := by
  simpa only [damp_sq] using!
    (memLp_two_iff_integrable_sq_norm (show AEStronglyMeasurable (damp f T)
      (volume.restrict (Ioi 0)) from MemLp.aestronglyMeasurable hf)).mp hf

private lemma abel_wave (v : ℝ) (hT : 0 < T) : AbelL2 (wave v) T := by
  have hm : Continuous (damp (wave v) T) := by unfold damp wave; fun_prop
  refine (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr ?_
  simpa only [damp_sq, weightedSquare, norm_wave, one_pow, mul_one,
    show ∀ t : ℝ, -t / T = -T⁻¹ * t from fun _ ↦ by ring] using!
    (integrableOn_exp_mul_Ioi (a := -T⁻¹) (by simp [hT]) 0)

private lemma abel_sub (hf : AbelL2 f T) (hg : AbelL2 g T) : AbelL2 (f - g) T :=
  have h : damp (f - g) T = damp f T - damp g T :=
    funext fun t ↦ by simp only [damp, Pi.sub_apply, sub_mul]
  by rw [AbelL2, h]; exact MemLp.sub hf hg

private lemma abel_poly (hT : 0 < T) (ω : ι → ℝ) (c : ι → ℂ) (B : Finset ι) :
    AbelL2 (poly ω c B) T :=
  have he : damp (poly ω c B) T =
      fun t ↦ ∑ i ∈ B, c i * damp (wave (ω i)) T t :=
    funext fun t ↦ by simp only [damp, poly, Finset.sum_mul, mul_assoc]
  by
    rw [AbelL2, he]
    exact memLp_finsetSum B (fun i _ ↦ MemLp.const_mul (abel_wave (ω i) hT) (c i))

private lemma abel_integrable_pair (hf : AbelL2 f T) (hg : AbelL2 g T) :
    IntegrableOn (fun t ↦ f t * conj (g t) * ↑(Real.exp (-t / T))) (Ioi 0) :=
  have he : (fun t ↦ f t * conj (g t) * ↑(Real.exp (-t / T))) =
      damp f T * star (damp g T) :=
    funext fun t ↦ by
      rw [Pi.mul_apply, Pi.star_apply, damp, damp, Complex.star_def, map_mul,
        Complex.conj_ofReal, mul_mul_mul_comm, ← Complex.ofReal_mul, ← Real.exp_add, add_halves]
  by rw [he]; exact MemLp.integrable_mul hf (MemLp.star hg)

private lemma abel_self (f : ℝ → ℂ) (T : ℝ) : abelCorr f f T = ↑(abelMean f T) := by
  simp only [abelCorr, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    ← Complex.ofReal_mul, integral_complex_ofReal, abelMean, weightedSquare,
    Complex.ofReal_div, mul_comm]

private lemma abel_conj (f g : ℝ → ℂ) (T : ℝ) : conj (abelCorr f g T) = abelCorr g f T := by
  simp only [abelCorr, map_div₀, Complex.conj_ofReal, ← integral_conj, map_mul,
    starRingEnd_self_apply, mul_comm]

private lemma abel_sub_left (hf : AbelL2 f T) (hg : AbelL2 g T) (hk : AbelL2 k T) :
    abelCorr (f - g) k T = abelCorr f k T - abelCorr g k T := by
  simp only [abelCorr, Pi.sub_apply, sub_mul, integral_sub (abel_integrable_pair hf hk)
    (abel_integrable_pair hg hk), sub_div]

private lemma abel_sub_right (hf : AbelL2 f T) (hg : AbelL2 g T) (hk : AbelL2 k T) :
    abelCorr k (f - g) T = abelCorr k f T - abelCorr k g T := by
  rw [← abel_conj, abel_sub_left hf hg hk, map_sub, abel_conj, abel_conj]

private lemma abel_captured (hf : AbelL2 f T) (hg : AbelL2 g T) :
    ↑(abelMean f T - abelMean (f - g) T) =
      abelCorr g f T + conj (abelCorr g f T) - abelCorr g g T := by
  rw [Complex.ofReal_sub, ← abel_self, ← abel_self,
    abel_sub_left hf hg (abel_sub hf hg), abel_sub_right hf hg hf, abel_sub_right hf hg hg,
    abel_conj]
  ring

private lemma abel_poly_left (hf : AbelL2 f T) (hT : 0 < T)
    (ω : ι → ℝ) (c : ι → ℂ) (B : Finset ι) :
    abelCorr (poly ω c B) f T = ∑ i ∈ B, c i * abelCorr (wave (ω i)) f T := by
  have hi (i : ι) (_ : i ∈ B) :
      Integrable (fun t ↦ c i *
        (wave (ω i) t * (conj (f t) * ↑(Real.exp (-t / T)))))
        (volume.restrict (Ioi 0)) := by
    simpa only [mul_assoc] using (abel_integrable_pair (abel_wave (ω i) hT) hf).const_mul (c i)
  simp only [abelCorr, poly, Finset.sum_mul, mul_assoc, integral_finsetSum B hi,
    integral_const_mul, Finset.sum_div, mul_div_assoc]

private lemma abel_wave_exact (v w : ℝ) (hT : 0 < T) :
    abelCorr (wave v) (wave w) T =
      (-1 / (((v - w : ℝ) : ℂ) * Complex.I - (T : ℂ)⁻¹)) / T :=
  let a := ((v - w : ℝ) : ℂ) * Complex.I - (T : ℂ)⁻¹
  have ha : a.re < 0 := by
    simp [a, ← Complex.ofReal_inv, hT]
  have he (t : ℝ) : wave v t * conj (wave w t) * ↑(Real.exp (-t / T)) =
      Complex.exp (a * t) := by
    rw [wave_sub, wave, Complex.ofReal_exp, ← Complex.exp_add,
      Complex.ofReal_div, Complex.ofReal_neg]
    unfold a
    congr 1
    ring
  by
    simp only [abelCorr, he, integral_exp_mul_complex_Ioi ha, Complex.ofReal_zero, mul_zero,
      Complex.exp_zero, a]

private lemma abel_wave_self (v : ℝ) (hT : 0 < T) :
    abelCorr (wave v) (wave v) T = 1 := by
  rw [abel_wave_exact v v hT]
  simp [Complex.ofReal_ne_zero.mpr hT.ne']

/-- Orthogonality with a single exponential weight. -/
theorem abel_orthogonality {v w : ℝ} (hne : v ≠ w) :
    Tendsto (abelCorr (wave v) (wave w)) atTop (𝓝 0) :=
  have hl : Tendsto (fun T : ℝ ↦ (T : ℂ)⁻¹) atTop (𝓝 0) := by
    simpa only [Complex.ofReal_inv, Complex.ofReal_zero] using!
      (tendsto_ofReal_iff.mpr (tendsto_inv_atTop_zero (𝕜 := ℝ)))
  let a := ((v - w : ℝ) : ℂ) * Complex.I
  have ha : a - 0 ≠ 0 := by
    rw [sub_zero]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hne)) Complex.I_ne_zero
  have h := ((tendsto_const_nhds (x := (-1 : ℂ))).div (hl.const_sub a) ha).mul hl
  by
    rw [mul_zero] at h
    exact h.congr' <| (eventually_gt_atTop 0).mono fun T ht ↦ by
      rw [abel_wave_exact v w ht, div_eq_mul_inv _ (T : ℂ)]
      rfl

open scoped Classical in
private lemma abel_term (hω : Function.Injective ω) (c : ι → ℂ) (i j : ι) :
    Tendsto (fun T ↦ c j * abelCorr (wave (ω j)) (wave (ω i)) T) atTop
      (𝓝 (if j = i then c j else 0)) :=
  if h : j = i then by
    rw [ite_eq_left h, h]
    exact tendsto_const_nhds.congr' <| (eventually_gt_atTop 0).mono fun T ht ↦ by
      simp only [abel_wave_self (ω i) ht, mul_one]
  else by simpa only [ite_eq_right h, mul_zero] using
    (abel_orthogonality (hω.ne h)).const_mul (c j)

open scoped Classical in
private lemma abel_poly_coeff (hω : Function.Injective ω) (c : ι → ℂ)
    (B : Finset ι) (i : ι) (hi : i ∈ B) :
    Tendsto (abelCorr (poly ω c B) (wave (ω i))) atTop (𝓝 (c i)) :=
  have h := tendsto_finsetSum B (fun j _ ↦ abel_term hω c i j)
  by
    rw [Finset.sum_ite_eq', ite_eq_left hi] at h
    exact h.congr' <| (eventually_gt_atTop 0).mono fun T ht ↦
      (abel_poly_left (abel_wave _ ht) ht ω c B).symm

private lemma abel_poly_limit {H : ℝ → ℝ → ℂ}
    (ha : ∀ᶠ T in atTop, AbelL2 (H T) T) (B : Finset ι)
    (hc : ∀ i ∈ B, Tendsto (fun T ↦ abelCorr (H T) (wave (ω i)) T) atTop (𝓝 (c i))) :
    Tendsto (fun T ↦ abelCorr (poly ω c B) (H T) T) atTop (𝓝 ↑(∑ i ∈ B, ‖c i‖ ^ 2)) :=
  have h := tendsto_finsetSum B (fun i hi ↦
    ((Complex.continuous_conj.tendsto _).comp (hc i hi)).const_mul (c i))
  by
    simp only [Function.comp_def, abel_conj, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      ← Complex.ofReal_sum] at h
    exact h.congr' <| (ha.and (eventually_gt_atTop 0)).mono fun T ht ↦
      (abel_poly_left ht.1 ht.2 ω c B).symm

/-- Abel energy minus captured energy. Both the averaging weight and the
function being approximated are allowed to depend on the length. -/
theorem abel_projection {H : ℝ → ℝ → ℂ}
    (ha : ∀ᶠ T in atTop, AbelL2 (H T) T) (hω : Function.Injective ω) (B : Finset ι)
    (hc : ∀ i ∈ B, Tendsto (fun T ↦ abelCorr (H T) (wave (ω i)) T) atTop (𝓝 (c i))) :
    Tendsto (fun T ↦ abelMean (H T) T - abelMean (H T - poly ω c B) T)
      atTop (𝓝 (∑ i ∈ B, ‖c i‖ ^ 2)) :=
  let h := abel_poly_limit ha B hc
  let p := abel_poly_limit (H := fun _ ↦ poly ω c B)
    ((eventually_gt_atTop 0).mono fun _ ht ↦ abel_poly ht ω c B) B (abel_poly_coeff hω c B)
  have ht := (h.add ((Complex.continuous_conj.tendsto _).comp h)).sub p
  by
    simp only [Function.comp_def, Complex.conj_ofReal, add_sub_cancel_right] at ht
    exact tendsto_ofReal_iff.mp (ht.congr' <|
      (ha.and (eventually_gt_atTop 0)).mono fun T hT ↦
        (abel_captured hT.1 (abel_poly hT.2 ω c B)).symm)

/-- Equation (10) follows from (9) and individual weighted coefficients
for every fixed finite set, with no restriction on the height truncations. -/
theorem weighted_tail_of_coefficients (rh : RiemannHypothesis) {H : ℝ → ℝ → ℂ}
    (ha : ∀ᶠ T in atTop, AbelL2 (H T) T)
    (he : Tendsto (fun T ↦ abelMean (H T) T) atTop (𝓝 (∑' ρ, ‖coefficient ρ‖ ^ 2)))
    (hc : ∀ ρ, Tendsto (fun T ↦ abelCorr (H T) (wave (frequency ρ)) T)
      atTop (𝓝 (coefficient ρ))) (B : Finset ZeroZeta) :
    WeightedTail H B :=
  ⟨(ha.and (eventually_gt_atTop 0)).mono fun _ ht ↦
      abel_integrable <| abel_sub ht.1 (abel_poly ht.2 _ _ _),
    by simpa only [sub_sub_cancel] using!
      he.sub (abel_projection ha (injective_frequency rh) B (fun ρ _ ↦ hc ρ))⟩

end Abel

end SquarefreeMean

namespace SquarefreeMean
section Smooth

open Set Metric Bornology Asymptotics

/-- Forward translation of the signal by a probability kernel on the unit interval.
Nonnegative times only sample the signal at nonnegative arguments. -/
def forwardSmooth (μ : Measure ℝ) (T t : ℝ) : ℂ :=
  ∫ v, signal (t + v * Real.exp (-T)) ∂μ

def mainBound : ℝ := 1 + 6 / Real.pi ^ 2

private lemma mainBound_pos : 0 < mainBound := by unfold mainBound; positivity

private lemma signal_measurable : Measurable signal :=
  have hm : Measurable (fun t ↦ count (Real.exp t)) :=
    (count_mono.comp Real.exp_monotone).measurable
  Complex.continuous_ofReal.measurable.comp
    ((show Continuous (fun t : ℝ ↦ Real.exp (-t / 4)) by fun_prop).measurable.mul
      (hm.sub (measurable_const.mul Real.continuous_exp.measurable)))

private lemma abs_error {x : ℝ} (hx : 0 ≤ x) : |error x| ≤ mainBound * x :=
  have h : 0 ≤ count x := by unfold count; positivity
  by
    rw [error]
    have hκ : 0 ≤ 6 / Real.pi ^ 2 * x := by positivity
    unfold mainBound
    rw [abs_sub_le_iff]
    constructor <;> linarith [count_le hx]

private lemma signal_bound (t : ℝ) : ‖signal t‖ ≤ mainBound * Real.exp (3 * t / 4) := by
  rw [signal, Complex.norm_real, Real.norm_eq_abs, abs_mul, Real.abs_exp]
  refine (mul_le_mul_of_nonneg_left (abs_error (Real.exp_pos t).le)
    (Real.exp_pos _).le).trans_eq ?_
  rw [mul_left_comm, ← Real.exp_add]
  ring_nf

private lemma count_card_inc {m n : ℕ} (h : m ≤ n) :
    ((Finset.Icc 1 n).filter Squarefree).card -
      ((Finset.Icc 1 m).filter Squarefree).card ≤ n - m :=
  have ha := Finset.Icc_subset_Icc_right (a := 1) h
  have hb : (Finset.Icc 1 n).filter Squarefree \ (Finset.Icc 1 m).filter Squarefree ⊆
      Finset.Icc 1 n \ Finset.Icc 1 m :=
    fun i hi ↦
      have hx := Finset.mem_sdiff.mp hi
      have hs := Finset.mem_filter.mp hx.1
      Finset.mem_sdiff.mpr ⟨hs.1, fun e ↦ hx.2 (Finset.mem_filter.mpr ⟨e, hs.2⟩)⟩
  by
    simpa only [Finset.card_sdiff_of_subset ha, Finset.card_sdiff_of_subset
      (Finset.filter_subset_filter Squarefree ha), Nat.card_Icc, Nat.add_sub_cancel] using
      Finset.card_le_card hb

private lemma count_inc {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) :
    count y - count x ≤ y - x + 1 :=
  have hf := Nat.floor_mono h
  have hm := Finset.card_le_card (Finset.filter_subset_filter Squarefree
    (Finset.Icc_subset_Icc_right (a := 1) hf))
  have hh := Nat.cast_le (α := ℝ) |>.mpr (count_card_inc hf)
  by
    rw [Nat.cast_sub hm, Nat.cast_sub hf] at hh
    unfold count
    linarith [Nat.floor_le (hx.trans h), Nat.lt_floor_add_one x]

private lemma error_inc {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) :
    |error y - error x| ≤ mainBound * (y - x) + 1 :=
  have hκ : 0 ≤ 6 / Real.pi ^ 2 * (y - x) := by
    exact mul_nonneg (by positivity) (sub_nonneg.mpr h)
  by
    unfold mainBound error
    rw [abs_sub_le_iff]
    constructor <;> linarith [count_inc hx h, count_mono h]

private lemma exp_increment {a b : ℝ} (hab : a ≤ b) :
    0 ≤ Real.exp b - Real.exp a ∧ Real.exp b - Real.exp a ≤ Real.exp b * (b - a) :=
  ⟨sub_nonneg.mpr (Real.exp_monotone hab), by
    have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (a - b)) (Real.exp_pos b).le
    rw [← Real.exp_add, add_sub_cancel] at h
    linarith⟩

private lemma signal_increment {t u : ℝ} (h : t ≤ u) :
    ‖signal u - signal t‖ ≤
      Real.exp (-t / 4) * (2 * mainBound * (Real.exp u * (u - t)) + 1) :=
  have h₀ := exp_increment h
  have h₁ := exp_increment (a := -u / 4) (b := -t / 4) (by linarith)
  have h₂ := (error_inc (Real.exp_pos t).le (Real.exp_monotone h)).trans
    (add_le_add_left (mul_le_mul_of_nonneg_left h₀.2 mainBound_pos.le) _)
  have h₃ : |Real.exp (-u / 4) - Real.exp (-t / 4)| ≤ Real.exp (-t / 4) * (u - t) := by
    rw [abs_sub_comm, abs_of_nonneg h₁.1]
    exact h₁.2.trans (mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le)
  have he : Real.exp (-u / 4) * error (Real.exp u) - Real.exp (-t / 4) * error (Real.exp t) =
      Real.exp (-t / 4) * (error (Real.exp u) - error (Real.exp t)) +
      (Real.exp (-u / 4) - Real.exp (-t / 4)) * error (Real.exp u) := by ring
  by
    rw [signal, signal, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, he]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, Real.abs_exp, abs_mul]
    exact (add_le_add (mul_le_mul_of_nonneg_left h₂ (Real.exp_pos _).le)
      (mul_le_mul h₃ (abs_error (Real.exp_pos u).le) (abs_nonneg _)
        (mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr h)))).trans_eq (by ring)

private lemma translate_error {t T v : ℝ} (hT : 0 ≤ T) (ht : t ≤ T) (hv : v ∈ Icc (0 : ℝ) 1) :
    ‖signal (t + v * Real.exp (-T)) - signal t‖ ≤
      Real.exp (-t / 4) * (2 * mainBound * Real.exp 1 + 1) :=
  have hp := Real.exp_pos (-T)
  have h₁ : v * Real.exp (-T) ≤ Real.exp (-T) := mul_le_of_le_one_left hp.le hv.2
  have h₂ := h₁.trans (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hT))
  have hu : t ≤ t + v * Real.exp (-T) := le_add_of_nonneg_right (mul_nonneg hv.1 hp.le)
  have h₃ : Real.exp (t + v * Real.exp (-T)) * (t + v * Real.exp (-T) - t) ≤ Real.exp 1 := by
    rw [add_sub_cancel_left]
    refine (mul_le_mul_of_nonneg_left h₁ (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add, Real.exp_le_exp]
    linarith
  (signal_increment hu).trans <| mul_le_mul_of_nonneg_left
    (add_le_add_left (mul_le_mul_of_nonneg_left h₃
      (mul_nonneg (by norm_num) mainBound_pos.le)) _) (Real.exp_pos _).le

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

private lemma smooth_point_bound {u t T v : ℝ} (ht : t ≤ u) (hv : v ∈ Icc (0 : ℝ) 1) :
    ‖signal (t + v * Real.exp (-T))‖ ≤ mainBound * Real.exp (3 * (u + Real.exp (-T)) / 4) :=
  (signal_bound _).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr <| by
    linarith [mul_le_of_le_one_left (Real.exp_pos (-T)).le hv.2]) mainBound_pos.le)

private lemma smooth_measurable (μ : Measure ℝ) [IsProbabilityMeasure μ] (T : ℝ) :
    StronglyMeasurable (forwardSmooth μ T) :=
  have hm : Measurable (fun z : ℝ × ℝ ↦ signal (z.1 + z.2 * Real.exp (-T))) :=
    signal_measurable.comp (by fun_prop)
  hm.stronglyMeasurable.integral_prod_right'

private lemma smooth_local (hs : ∀ᵐ v ∂μ, v ∈ Icc (0 : ℝ) 1) (T : ℝ) :
    LocalL2 (forwardSmooth μ T) :=
  fun a b ↦ MemLp.of_bound (smooth_measurable μ T).aestronglyMeasurable
    (mainBound * Real.exp (3 * (b + Real.exp (-T)) / 4))
    (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ by
      simpa [forwardSmooth] using norm_integral_le_of_norm_le_const
        (f := fun v ↦ signal (t + v * Real.exp (-T)))
        (hs.mono fun _ hv ↦ smooth_point_bound ht.2 hv))

/-- A bound uniform over probability kernels supported in the unit interval.
The scale is chosen so that the underlying integer count moves only a bounded distance. -/
theorem forward_error (hs : ∀ᵐ v ∂μ, v ∈ Icc (0 : ℝ) 1) {T t : ℝ}
    (hT : 0 ≤ T) (ht : t ≤ T) :
    ‖forwardSmooth μ T t - signal t‖ ≤
      Real.exp (-t / 4) * (2 * mainBound * Real.exp 1 + 1) :=
  have hi : Integrable (fun v ↦ signal (t + v * Real.exp (-T))) μ :=
    Integrable.of_bound (signal_measurable.comp (by fun_prop)).aestronglyMeasurable _
      (hs.mono fun _ hv ↦ smooth_point_bound ht hv)
  by
    simpa only [integral_sub hi (integrable_const _), integral_const, probReal_univ, one_smul,
      mul_one, forwardSmooth] using norm_integral_le_of_norm_le_const
        (f := fun v ↦ signal (t + v * Real.exp (-T)) - signal t)
        (hs.mono fun _ hv ↦ translate_error hT ht hv)

private lemma smooth_mean_bound (hs : ∀ᵐ v ∂μ, v ∈ Icc (0 : ℝ) 1) {T : ℝ} (hT : 0 < T) :
    meanSquare (signal - forwardSmooth μ T) 0 T ≤
      2 * (2 * mainBound * Real.exp 1 + 1) ^ 2 / T :=
  let B := 2 * mainBound * Real.exp 1 + 1
  have hi := (integrableOn_exp_mul_Ioi (a := -1 / 2) (by norm_num) 0).mul_const (B ^ 2)
  have hm := (signal_localL2 0 T).sub (smooth_local hs T 0 T)
  have hb : ∀ t ∈ Ioc 0 T, ‖(signal - forwardSmooth μ T) t‖ ^ 2 ≤
      Real.exp ((-1 / 2) * t) * B ^ 2 :=
    fun t ht ↦ by
      rw [Pi.sub_apply, norm_sub_rev]
      refine (pow_le_pow_left₀ (norm_nonneg _) (forward_error hs hT.le ht.2) 2).trans_eq ?_
      rw [mul_pow, sq (Real.exp _), ← Real.exp_add, show -t / 4 + -t / 4 = (-1 / 2) * t by ring]
  have he := setIntegral_mono_on ((memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm)
    (IntegrableOn.mono_set hi Ioc_subset_Ioi_self) measurableSet_Ioc hb
  have hn := setIntegral_mono_set (s := Ioc 0 T) hi
    (Eventually.of_forall fun t ↦ mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
    (Eventually.of_forall fun _ h ↦ Ioc_subset_Ioi_self h)
  by
    rw [meanSquare, sub_zero]
    refine div_le_div_of_nonneg_right ((he.trans hn).trans_eq ?_) hT.le
    rw [integral_mul_const, integral_exp_mul_Ioi (by norm_num : (-1 / 2 : ℝ) < 0) 0]
    norm_num [B]

/-- Removal of the forward smoothing at scale exp(-T). -/
theorem forward_error_limit (hs : ∀ᵐ v ∂μ, v ∈ Icc (0 : ℝ) 1) :
    Tendsto (fun T ↦ meanSquare (signal - forwardSmooth μ T) 0 T) atTop (𝓝 0) :=
  squeeze_zero'
    ((eventually_gt_atTop 0).mono fun T hT ↦ mean_nonneg _ (x := 0) (y := T) (by simpa))
    ((eventually_gt_atTop 0).mono fun _ hT ↦ smooth_mean_bound hs hT)
    (tendsto_const_nhds.div_atTop tendsto_id)

end Smooth

end SquarefreeMean

namespace SquarefreeMean
section Samples

open Set Metric Bornology Asymptotics

/-- The smoothing multiplier at the unshifted Mellin argument. -/
def multiplier (μ : Measure ℝ) (T : ℝ) (s : ℂ) : ℂ :=
  ∫ v, twist s (-(v * Real.exp (-T))) ∂μ

/-- The reflected sample is the conjugate of the transform at this point. -/
def samplePoint (T : ℝ) (ρ : ZeroZeta) : ℂ := ρ.val / 2 + (T : ℂ)⁻¹

/-- The normalized value of the smoothed transform to the right of one pole. -/
def sample (μ : Measure ℝ) (T : ℝ) (ρ : ZeroZeta) : ℂ :=
  corrected (samplePoint T ρ) / T * multiplier μ T (samplePoint T ρ)

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

private lemma small_shift {T v : ℝ} (ht : 0 ≤ T) (hv : v ∈ Icc (0 : ℝ) 1) :
    v * Real.exp (-T) ∈ Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg hv.1 (Real.exp_pos _).le, (mul_le_of_le_one_left (Real.exp_pos _).le hv.2).trans
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht))⟩

private lemma twist_compact_bound {s : ℂ} {R t : ℝ} (hs : s.re ≤ R) (ht : t ∈ Icc (-1 : ℝ) 0) :
    ‖twist s t‖ ≤ Real.exp (|R| + 1) := by
  rw [norm_twist, Real.exp_le_exp]
  nlinarith [le_abs_self R, abs_nonneg R, ht.1, ht.2]

private lemma multiplier_limit (hm : ∀ᵐ v ∂μ, v ∈ Icc (0 : ℝ) 1)
    {s : ℝ → ℂ} {z : ℂ} (hs : Tendsto s atTop (𝓝 z)) :
    Tendsto (fun T ↦ multiplier μ T (s T)) atTop (𝓝 1) :=
  have h₁ := (Complex.continuous_re.tendsto z).comp hs
  have h₂ : Tendsto (fun T : ℝ ↦ Real.exp (-T)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  have hd : ∀ᶠ T in atTop, ∀ᵐ v ∂μ,
      ‖twist (s T) (-(v * Real.exp (-T)))‖ ≤ Real.exp (|z.re + 1| + 1) :=
    ((h₁.eventually_lt_const (lt_add_one _)).and (eventually_ge_atTop 0)).mono
      fun T ht ↦ hm.mono fun v hv ↦
        have h := small_shift ht.2 hv
        twist_compact_bound ht.1.le ⟨neg_le_neg h.2, neg_nonpos.mpr h.1⟩
  have he (v : ℝ) : Tendsto (fun T ↦ twist (s T) (-(v * Real.exp (-T)))) atTop (𝓝 1) := by
    simpa only [twist, mul_zero, neg_zero, Complex.ofReal_zero, Complex.exp_zero] using!
      ((hs.const_sub (1 / 4)).mul (tendsto_ofReal_iff.mpr (h₂.const_mul v).neg)).cexp
  by
    simpa only [integral_const, probReal_univ, one_smul, multiplier] using!
      tendsto_integral_filter_of_dominated_convergence (μ := μ)
        (F := fun T v ↦ twist (s T) (-(v * Real.exp (-T)))) (f := fun _ ↦ 1)
        (fun _ ↦ Real.exp (|z.re + 1| + 1))
        (Eventually.of_forall fun T ↦ (show Continuous (fun v : ℝ ↦
          twist (s T) (-(v * Real.exp (-T)))) by unfold twist; fun_prop).aestronglyMeasurable)
        hd (integrable_const _) (Eventually.of_forall he)

private lemma inv_complex_top : Tendsto (fun T : ℝ ↦ (T : ℂ)⁻¹) atTop (𝓝 0) := by
  simpa only [Complex.ofReal_inv, Complex.ofReal_zero] using!
    (tendsto_ofReal_iff.mpr (tendsto_inv_atTop_zero (𝕜 := ℝ)))

private lemma sample_point_limit (ρ : ZeroZeta) :
    Tendsto (fun T ↦ samplePoint T ρ) atTop (𝓝 (ρ.val / 2)) := by
  simpa only [add_zero, samplePoint] using! inv_complex_top.const_add (ρ.val / 2)

private lemma sample_point_re (rh : RiemannHypothesis) (T : ℝ) (ρ : ZeroZeta) :
    (samplePoint T ρ).re = 1 / 4 + T⁻¹ := by
  rw [samplePoint, Complex.add_re, Complex.div_ofNat_re, critical rh, ← Complex.ofReal_inv,
    Complex.ofReal_re]
  ring

private lemma sample_transform_limit (hc : Conditions) (ρ : ZeroZeta) :
    Tendsto (fun T ↦ corrected (samplePoint T ρ) / T) atTop (𝓝 (coefficient ρ)) :=
  have hn : ρ.val / 2 - 1 ≠ 0 := sub_ne_zero.mpr fun h ↦ by
    have hh := congrArg Complex.re h
    rw [Complex.div_ofNat_re, critical hc.1, Complex.one_re] at hh
    norm_num at hh
  have hu : Tendsto (fun T ↦ 2 * samplePoint T ρ) atTop (𝓝[≠] ρ.val) :=
    tendsto_nhdsWithin_iff.mpr ⟨by
      simpa only [mul_div_cancel₀ _ (two_ne_zero (α := ℂ))] using!
        (sample_point_limit ρ).const_mul 2,
      (eventually_gt_atTop 0).mono fun T hT ↦ by
        change 2 * samplePoint T ρ ≠ ρ.val
        rw [samplePoint, mul_add, mul_div_cancel₀ _ two_ne_zero]
        exact
          (add_ne_left.mpr (mul_ne_zero two_ne_zero
            (inv_ne_zero (Complex.ofReal_ne_zero.mpr hT.ne'))))⟩
  have ht : Tendsto (fun T ↦ transform (samplePoint T ρ) / T) atTop (𝓝 (coefficient ρ)) := by
    refine ((residue_limit hc.1 hc.2.1 ρ).comp hu).congr fun T ↦ ?_
    rw [Function.comp_apply, mul_div_cancel_left₀ _ (two_ne_zero (α := ℂ)),
      div_eq_mul_inv (transform _), mul_comm (transform _)]
    simp only [samplePoint, add_sub_cancel_left]
  have hm := ((tendsto_const_nhds (x := (riemannZeta 2)⁻¹)).div
    ((sample_point_limit ρ).sub_const 1) hn).mul inv_complex_top
  by
    rw [mul_zero] at hm
    have h := ht.sub hm
    rw [sub_zero] at h
    exact h.congr fun T ↦ by simp only [Pi.div_apply, corrected, div_eq_mul_inv, sub_mul]

/-- Each reflected sample tends to the actual coefficient prior to conjugation. -/
theorem sample_limit (hm : ∀ᵐ v ∂μ, v ∈ Icc (0 : ℝ) 1) (hc : Conditions) (ρ : ZeroZeta) :
    Tendsto (fun T ↦ sample μ T ρ) atTop (𝓝 (coefficient ρ)) := by
  simpa only [sample, mul_one] using!
    (sample_transform_limit hc ρ).mul (multiplier_limit hm (sample_point_limit ρ))

end Samples

end SquarefreeMean

namespace SquarefreeMean
section Whole

open Set Metric Bornology Asymptotics

def causal : ℝ → ℂ := (Ioi (0 : ℝ)).indicator signal

def bilateral (μ : Measure ℝ) (T t : ℝ) : ℂ :=
  ∫ v, causal (t + v * Real.exp (-T)) ∂μ

private def negPart (μ : Measure ℝ) (T : ℝ) (s : ℂ) : ℂ :=
  ∫ t in Ioc (-1 : ℝ) 0, bilateral μ T t * twist s t

private def posPart (μ : Measure ℝ) (T : ℝ) (s : ℂ) : ℂ :=
  ∫ t in Ioi (0 : ℝ), forwardSmooth μ T t * twist s t

private lemma compact_twist_diff {ν : Measure ℝ} [IsFiniteMeasure ν]
    {a : ℝ → ℂ} {u : ℝ → ℝ} (ha : Integrable a ν)
    (hu : Measurable u) (hb : ∀ᵐ v ∂ν, u v ∈ Icc (-1 : ℝ) 0)
    (s : ℂ) : DifferentiableAt ℂ (fun z ↦ ∫ v, a v * twist z (u v) ∂ν) s :=
  let B := Real.exp (|s.re + 1| + 1)
  let J (z : ℂ) (v : ℝ) := a v * (twist z (u v) * (-1 * u v))
  have hm (z : ℂ) : Measurable (fun v ↦ twist z (u v)) :=
    (show Continuous (twist z) by unfold twist; fun_prop).measurable.comp hu
  have ht : {z : ℂ | z.re < s.re + 1} ∈ 𝓝 s :=
    (isOpen_lt Complex.continuous_re continuous_const).mem_nhds (lt_add_one _)
  have hd : ∀ᵐ v ∂ν, ∀ z ∈ {z : ℂ | z.re < s.re + 1}, ‖J z v‖ ≤ ‖a v‖ * B :=
    hb.mono fun v hv z (hz : z.re < s.re + 1) ↦ by
      have hv' : ‖(u v : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
        exact ⟨hv.1, hv.2.trans zero_le_one⟩
      unfold J
      rw [norm_mul, norm_mul, norm_mul, norm_neg, norm_one, one_mul]
      exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_right (norm_nonneg _) hv').trans
        (twist_compact_bound hz.le hv)) (norm_nonneg _)
  (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun z v ↦ a v * twist z (u v))
    (F' := J) ht (Eventually.of_forall fun z ↦
      ha.aestronglyMeasurable.mul (hm z).aestronglyMeasurable)
    (ha.mul_bdd (hm s).aestronglyMeasurable
      (hb.mono fun _ h ↦ twist_compact_bound (lt_add_one _).le h))
    (ha.aestronglyMeasurable.mul ((hm s).mul (measurable_const.mul
      (Complex.continuous_ofReal.measurable.comp hu))).aestronglyMeasurable)
    hd (ha.norm.mul_const _)
    (Eventually.of_forall fun v z _ ↦ (twist_deriv z (u v)).const_mul (a v))).2.differentiableAt

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {T : ℝ}

private lemma causal_meas : Measurable causal := signal_measurable.indicator measurableSet_Ioi

private lemma negative_bound (hs : ∀ᵐ v ∂μ, v ∈ Icc (0 : ℝ) 1) (ht : 0 ≤ T)
    {t : ℝ} (h : t ≤ 0) : ‖bilateral μ T t‖ ≤ mainBound * Real.exp 1 :=
  have hb : ∀ᵐ v ∂μ, ‖causal (t + v * Real.exp (-T))‖ ≤ mainBound * Real.exp 1 :=
    hs.mono fun v hv ↦ by
      have he := (small_shift ht hv).2
      unfold causal
      rw [Set.indicator]
      split_ifs with hi
      · exact (signal_bound _).trans (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (by linarith)) mainBound_pos.le)
      · rw [norm_zero]
        exact mul_nonneg mainBound_pos.le (Real.exp_pos _).le
  by simpa [bilateral] using norm_integral_le_of_norm_le_const hb

private lemma bilateral_meas (μ : Measure ℝ) [IsProbabilityMeasure μ] (T : ℝ) :
    StronglyMeasurable (bilateral μ T) :=
  have hm : Measurable (fun z : ℝ × ℝ ↦ causal (z.1 + z.2 * Real.exp (-T))) :=
    causal_meas.comp (by fun_prop)
  hm.stronglyMeasurable.integral_prod_right'

private lemma negative_int (hs : ∀ᵐ v ∂μ, v ∈ Icc (0 : ℝ) 1) (ht : 0 ≤ T) :
    IntegrableOn (bilateral μ T) (Ioc (-1 : ℝ) 0) :=
  Integrable.of_bound (bilateral_meas μ T).aestronglyMeasurable _
    (ae_restrict_of_forall_mem measurableSet_Ioc fun _ h ↦ negative_bound hs ht h.2)

private lemma negative_diff (hs : ∀ᵐ v ∂μ, v ∈ Icc (0 : ℝ) 1) (ht : 0 ≤ T) :
    Differentiable ℂ (negPart μ T) :=
  fun s ↦ compact_twist_diff (negative_int hs ht) measurable_id
    (ae_restrict_of_forall_mem measurableSet_Ioc fun _ h ↦ Ioc_subset_Icc_self h) s

private lemma multiplier_diff (hs : ∀ᵐ v ∂μ, v ∈ Icc (0 : ℝ) 1) (ht : 0 ≤ T) :
    Differentiable ℂ (multiplier μ T) :=
  fun s ↦ by
    have h := compact_twist_diff (integrable_const (μ := μ) (1 : ℂ))
      (u := fun v ↦ -(v * Real.exp (-T))) (by fun_prop) (hs.mono fun v hv ↦
        ⟨neg_le_neg (small_shift ht hv).2, neg_nonpos.mpr (small_shift ht hv).1⟩) s
    simpa only [one_mul, multiplier] using! h

private lemma negative_uniform (hs : ∀ᵐ v ∂μ, v ∈ Icc (0 : ℝ) 1) (ht : 0 ≤ T)
    {s : ℂ} (h : s.re ≤ 2) :
    ‖negPart μ T s‖ ≤ mainBound * Real.exp 1 * Real.exp (|2| + 1) := by
  have hb : ∀ᵐ t ∂volume.restrict (Ioc (-1 : ℝ) 0),
      ‖bilateral μ T t * twist s t‖ ≤ mainBound * Real.exp 1 * Real.exp (|2| + 1) :=
    ae_restrict_of_forall_mem measurableSet_Ioc fun t hh ↦ by
      rw [norm_mul]
      exact mul_le_mul (negative_bound hs ht hh.2)
        (twist_compact_bound h (Ioc_subset_Icc_self hh)) (norm_nonneg _)
        (mul_nonneg mainBound_pos.le (Real.exp_pos _).le)
  simpa [negPart] using norm_integral_le_of_norm_le_const hb

omit [IsProbabilityMeasure μ] in
private lemma bilateral_pos (hs : ∀ᵐ v ∂μ, v ∈ Icc (0 : ℝ) 1) (ht : 0 ≤ T)
    {t : ℝ} (h : 0 < t) : bilateral μ T t = forwardSmooth μ T t :=
  integral_congr_ae <| hs.mono fun v hv ↦
    indicator_of_mem (show t + v * Real.exp (-T) ∈ Ioi (0 : ℝ) from
      h.trans_le (le_add_of_nonneg_right (small_shift ht hv).1)) _

omit [IsProbabilityMeasure μ] in
private lemma bilateral_zero (hs : ∀ᵐ v ∂μ, v ∈ Icc (0 : ℝ) 1) (ht : 0 ≤ T)
    {t : ℝ} (h : t ≤ -1) : bilateral μ T t = 0 :=
  integral_eq_zero_of_ae <| hs.mono fun v hv ↦
    indicator_of_notMem (show t + v * Real.exp (-T) ∉ Ioi (0 : ℝ) from
      not_lt.mpr (by linarith [(small_shift ht hv).2])) _

private lemma shifted_integrand (s : ℂ) (r t : ℝ) :
    causal (t + r) * twist s t =
      (Ioi (0 : ℝ)).indicator (fun u ↦ signal u * twist s u) (t + r) * twist s (-r) := by
  by_cases h : t + r ∈ Ioi (0 : ℝ)
  · rw [causal, indicator_of_mem h, indicator_of_mem h, mul_assoc, twist_shift,
      add_sub_cancel_right]
  · rw [causal, indicator_of_notMem h, indicator_of_notMem h, zero_mul, zero_mul]

private lemma whole_laplace_pair (hm : ∀ᵐ v ∂μ, v ∈ Icc (0 : ℝ) 1) (ht : 0 ≤ T)
    {s : ℂ} (hs : 1 < s.re) :
    Integrable (fun t ↦ bilateral μ T t * twist s t) ∧
    (∫ t, bilateral μ T t * twist s t) = corrected s * multiplier μ T s := by
  let G := (Ioi (0 : ℝ)).indicator (fun t ↦ signal t * twist s t)
  let F := fun v t : ℝ ↦ causal (t + v * Real.exp (-T)) * twist s t
  have hi : Integrable G := (integrable_indicator_iff measurableSet_Ioi).mpr
    (signal_laplace hs).1
  have hj (v : ℝ) : Integrable (F v) := by
    simp only [F, shifted_integrand]
    exact (hi.comp_add_right _).mul_const _
  have hf : Measurable (Function.uncurry F) :=
    (causal_meas.comp (by fun_prop)).mul (by unfold twist; fun_prop)
  have hnorm (v : ℝ) : (∫ t, ‖F v t‖) =
      (∫ t, ‖G t‖) * ‖twist s (-(v * Real.exp (-T)))‖ := by
    simp only [F, shifted_integrand, norm_mul, integral_mul_const]
    rw [integral_add_right_eq_self (fun t ↦ ‖G t‖)]
  have hnorm' : Integrable (fun v ↦ ∫ t, ‖F v t‖) μ := by
    simp only [hnorm]
    exact (Integrable.of_bound (show Continuous (fun v : ℝ ↦
      ‖twist s (-(v * Real.exp (-T)))‖) by unfold twist; fun_prop).aestronglyMeasurable
        (Real.exp (|s.re| + 1)) (hm.mono fun v hv ↦ by
          rw [norm_norm]
          exact twist_compact_bound le_rfl
            ⟨neg_le_neg (small_shift ht hv).2, neg_nonpos.mpr (small_shift ht hv).1⟩)).const_mul _
  have hp : Integrable (Function.uncurry F) (μ.prod volume) :=
    (integrable_prod_iff hf.aestronglyMeasurable).mpr ⟨Eventually.of_forall hj, hnorm'⟩
  have hval (v : ℝ) : (∫ t, F v t) =
      corrected s * twist s (-(v * Real.exp (-T))) := by
    simp only [F, shifted_integrand, integral_mul_const]
    rw [integral_add_right_eq_self G]
    unfold G
    rw [integral_indicator measurableSet_Ioi, (signal_laplace hs).2]
  have hb (t : ℝ) : (∫ v, F v t ∂μ) = bilateral μ T t * twist s t := by
    rw [bilateral, ← integral_mul_const]
  have hw : Integrable (fun t ↦ bilateral μ T t * twist s t) := by
    have hu : Integrable (fun t ↦ ∫ v, F v t ∂μ) := hp.integral_prod_right
    simpa only [hb] using hu
  have hmain := integral_integral_swap hp
  simp only [hval, hb, integral_const_mul] at hmain
  exact ⟨hw,hmain.symm⟩

private lemma whole_laplace (hm : ∀ᵐ v ∂μ, v ∈ Icc (0 : ℝ) 1) (ht : 0 ≤ T)
    {s : ℂ} (hs : 1 < s.re) :
    negPart μ T s + posPart μ T s = corrected s * multiplier μ T s := by
  obtain ⟨hw,hmain⟩ := whole_laplace_pair hm ht hs
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioi (-1 : ℝ))
    (f := fun t ↦ bilateral μ T t * twist s t) (fun t h ↦ by rw [bilateral_zero hm ht (le_of_not_gt h), zero_mul]),
    ← Ioc_union_Ioi_eq_Ioi (show (-1 : ℝ) ≤ 0 by norm_num),
    setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hw.integrableOn
      hw.integrableOn, setIntegral_congr_fun (s := Ioi 0) measurableSet_Ioi
      (g := fun t ↦ forwardSmooth μ T t * twist s t)
      (fun t h ↦ congrArg (· * twist s t) (bilateral_pos hm ht h))] at hmain
  exact hmain

end Whole

end SquarefreeMean

namespace SquarefreeMean
section Continuation

open Set Metric Bornology Asymptotics

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {T : ℝ} {s : ℂ}

private lemma exp_decay_L2 {r : ℝ} (hr : 0 < r) :
    MemLp (fun t ↦ Real.exp (-r * t)) 2 (volume.restrict (Ioi (0 : ℝ))) :=
  have hm : Continuous (fun t : ℝ ↦ Real.exp (-r * t)) := by fun_prop
  by
    refine (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr ?_
    simpa only [Real.norm_of_nonneg (Real.exp_pos _).le, sq, ← Real.exp_add, ← add_mul] using!
      (integrableOn_exp_mul_Ioi (a := -r + -r) (by linarith) 0)

omit [IsProbabilityMeasure μ] in
private lemma pos_domination (ha : AbelL2 (forwardSmooth μ T) T) {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun t ↦ ‖damp (forwardSmooth μ T) T t‖ * Real.exp (-r * t)) (Ioi 0) :=
  (MemLp.norm ha).integrable_mul (exp_decay_L2 hr)

private lemma pos_weight (T t : ℝ) (f : ℝ → ℂ) (s : ℂ) :
    ‖f t * twist s t‖ = ‖damp f T t‖ * Real.exp ((1 / 4 + T⁻¹ / 2 - s.re) * t) := by
  rw [damp, norm_mul, norm_mul, Complex.norm_of_nonneg (Real.exp_pos _).le,
    norm_twist, mul_assoc, ← Real.exp_add]
  congr 2
  ring

private lemma pos_diff (ha : AbelL2 (forwardSmooth μ T) T)
    (hz : 1 / 4 + T⁻¹ / 2 < s.re) : DifferentiableAt ℂ (posPart μ T) s :=
  let f := forwardSmooth μ T
  let a := 1 / 4 + T⁻¹ / 2
  let r := (s.re - a) / 4
  have hr : 0 < r := by unfold r a; linarith
  have hm := (smooth_measurable μ T).aestronglyMeasurable
    (μ := volume.restrict (Ioi (0 : ℝ)))
  have htm (z : ℂ) : Continuous (twist z) := by unfold twist; fun_prop
  have hi : IntegrableOn (fun t ↦ f t * twist s t) (Ioi 0) :=
    (pos_domination ha hr).mono' (hm.mul (htm s).aestronglyMeasurable) <|
      ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : 0 < t) ↦ by
        change ‖f t * twist s t‖ ≤ ‖damp f T t‖ * Real.exp (-r * t)
        rw [pos_weight]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_right ?_ ht.le)) (norm_nonneg _)
        unfold r a
        linarith
  let J (z : ℂ) (t : ℝ) := f t * (twist z t * (-1 * t))
  have hnb : {z : ℂ | a + 2 * r < z.re} ∈ 𝓝 s :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by
      change a + 2 * r < s.re
      unfold r a
      linarith)
  have hb : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), ∀ z ∈ {z : ℂ | a + 2 * r < z.re},
      ‖J z t‖ ≤ ‖damp f T t‖ * Real.exp (-r * t) * r⁻¹ :=
    ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : 0 < t) z (h : a + 2 * r < z.re) ↦ by
      have he : t ≤ Real.exp (r * t) * r⁻¹ := by
        rw [← div_eq_mul_inv, le_div_iff₀ hr]
        linarith [Real.add_one_le_exp (r * t)]
      unfold J
      rw [← mul_assoc, norm_mul, pos_weight, norm_mul, norm_neg, norm_one, one_mul,
        Complex.norm_of_nonneg ht.le]
      refine (mul_le_mul_of_nonneg_left he (by positivity)).trans ?_
      rw [← mul_assoc, mul_assoc ‖damp _ _ _‖, ← Real.exp_add]
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
        (norm_nonneg _)) (inv_nonneg.mpr hr.le)
      unfold a at h
      nlinarith
  (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun z t ↦ f t * twist z t)
    (F' := J) hnb (Eventually.of_forall fun z ↦ hm.mul (htm z).aestronglyMeasurable)
    hi (hm.mul (show Continuous (fun t : ℝ ↦ twist s t * (-1 * t)) by
      unfold twist; fun_prop).aestronglyMeasurable)
    hb ((pos_domination ha hr).mul_const _)
    (Eventually.of_forall fun t z _ ↦ (twist_deriv z t).const_mul (f t))).2.differentiableAt

private lemma regular_quotient (h0 : s ≠ 0) (h1 : s ≠ 1) (h2 : 2 * s ≠ 1)
    (hn : riemannZeta (2 * s) ≠ 0) :
    regularNum s = regularDen s * corrected s := by
  rw [corrected, transform, regularNum_eq h0 h1 h2, regularDen_eq h2, mul_sub]
  congr 1
  · rw [← mul_div_assoc, mul_right_comm (regularFactor _), mul_div_mul_right _ _ hn]
  · ring

private lemma regular_contour_identity (hm : ∀ᵐ v ∂μ, v ∈ Icc (0 : ℝ) 1) (ht : 1 ≤ T)
    (ha : AbelL2 (forwardSmooth μ T) T) (hz : 1 / 4 + T⁻¹ / 2 < s.re) :
    regularDen s * (negPart μ T s + posPart μ T s) = regularNum s * multiplier μ T s :=
  let a := 1 / 4 + T⁻¹ / 2
  let U := {z : ℂ | a < z.re}
  let f := fun z ↦ regularDen z * (negPart μ T z + posPart μ T z)
  let g := fun z ↦ regularNum z * multiplier μ T z
  have ht₀ := zero_le_one.trans ht
  have ha₀ : 0 < a := by unfold a; positivity
  have hop : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hf : DifferentiableOn ℂ f U := fun z (h : a < z.re) ↦
    (((regular_diff_pair z (ha₀.trans h)).1).mul
      ((negative_diff hm ht₀ z).add (pos_diff ha h))).differentiableWithinAt
  have hg : DifferentiableOn ℂ g U := fun z (h : a < z.re) ↦
    (((regular_diff_pair z (ha₀.trans h)).2).mul
      (multiplier_diff hm ht₀ z)).differentiableWithinAt
  have hc : IsPreconnected U := (convex_halfSpace_gt Complex.reLm.isLinear a).isPreconnected
  have h₂ : (2 : ℂ) ∈ U := by
    change 1 / 4 + T⁻¹ / 2 < (2 : ℂ).re
    norm_num
    linarith [inv_le_one_of_one_le₀ ht]
  have he : f =ᶠ[𝓝 2] g :=
    ((Complex.continuous_re.tendsto 2).eventually (lt_mem_nhds
      (show 1 < (2 : ℂ).re by norm_num))).mono fun z h ↦ by
        have h0 : z ≠ 0 := fun e ↦ by norm_num [e] at h
        have h1 : z ≠ 1 := fun e ↦ by norm_num [e] at h
        have h2 : 2 * z ≠ 1 := fun e ↦ by
          have hh := congrArg Complex.re e
          simp at hh
          linarith
        have hn : riemannZeta (2 * z) ≠ 0 :=
          riemannZeta_ne_zero_of_one_le_re (by simp; linarith)
        unfold f g
        rw [whole_laplace hm ht₀ h, regular_quotient h0 h1 h2 hn, mul_assoc]
  (hf.analyticOnNhd hop).eqOn_of_preconnected_of_eventuallyEq (hg.analyticOnNhd hop)
    hc h₂ he hz

private lemma sample_regular_core (rh : RiemannHypothesis) (ρ : ZeroZeta) (ht : 8 ≤ T) :
    let z := samplePoint T ρ
    z ≠ 0 ∧ z ≠ 1 ∧ 2 * z ≠ 1 ∧ riemannZeta (2 * z) ≠ 0 :=
  let z := samplePoint T ρ
  have h₀ : 0 < T := by linarith
  have ht' : T⁻¹ ≤ 1 / 8 := by simpa only [one_div] using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 8) ht
  have hz : 1 / 4 < z.re := by
    unfold z
    rw [sample_point_re rh]
    exact lt_add_of_pos_right _ (inv_pos.mpr h₀)
  have hz' : z.re < 1 / 2 := by unfold z; rw [sample_point_re rh]; linarith
  have h0 : z ≠ 0 := fun e ↦ by norm_num [e] at hz
  have h1 : z ≠ 1 := fun e ↦ by norm_num [e] at hz'
  have h2 : 2 * z ≠ 1 := fun e ↦ by
    have hh := congrArg Complex.re e
    simp at hh
    linarith
  have hn : riemannZeta (2 * z) ≠ 0 := fun h ↦ by
    have hh := rh _ h (pos_nontrivial (by simp; linarith)) h2
    simp at hh
    linarith
  ⟨h0,h1,h2,hn⟩

private lemma sample_regular (rh : RiemannHypothesis) (ρ : ZeroZeta) (ht : 8 ≤ T) :
    regularDen (samplePoint T ρ) ≠ 0 ∧
    regularNum (samplePoint T ρ) = regularDen (samplePoint T ρ) * corrected (samplePoint T ρ) :=
  let z := samplePoint T ρ
  have ⟨h0,h1,h2,hn⟩ := sample_regular_core rh ρ ht
  have hm : regularFactor z ≠ 0 :=
    div_ne_zero (mul_ne_zero (sub_ne_zero.mpr (Ne.symm (inv_ne_one.mpr h1)))
      (sub_ne_zero.mpr h2)) (pow_ne_zero _ h0)
  ⟨by rw [regularDen_eq h2]; exact mul_ne_zero hm hn, regular_quotient h0 h1 h2 hn⟩

private lemma sample_twist (rh : RiemannHypothesis) (ρ : ZeroZeta) (T t : ℝ) :
    twist (samplePoint T ρ) t =
      conj (wave (frequency ρ) t) * ↑(Real.exp (-t / T)) := by
  have he : ρ.val / 2 = (1 / 4 : ℂ) + frequency ρ * Complex.I := by
    apply Complex.ext <;> simp [Complex.div_ofNat_re, Complex.div_ofNat_im,
      critical rh, frequency]
    ring
  rw [twist, samplePoint, he, wave, ← Complex.exp_conj, Complex.ofReal_exp, ← Complex.exp_add,
    map_mul, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I,
    Complex.ofReal_div, Complex.ofReal_neg]
  congr 1
  ring

private lemma abel_sample_eq (rh : RiemannHypothesis) (hm : ∀ᵐ v ∂μ, v ∈ Icc (0 : ℝ) 1)
    (ha : AbelL2 (forwardSmooth μ T) T) (ht : 8 ≤ T) (ρ : ZeroZeta) :
    abelCorr (forwardSmooth μ T) (wave (frequency ρ)) T =
      sample μ T ρ - negPart μ T (samplePoint T ρ) / T :=
  have hi := sample_regular rh ρ ht
  have hc := regular_contour_identity hm (by linarith) ha
    (s := samplePoint T ρ) (by rw [sample_point_re rh]; linarith [inv_pos.mpr (by linarith : 0 < T)])
  have he : posPart μ T (samplePoint T ρ) / T =
      abelCorr (forwardSmooth μ T) (wave (frequency ρ)) T := by
    simp only [posPart, sample_twist rh, mul_assoc, abelCorr]
  by
    rw [hi.2, mul_assoc] at hc
    have h := mul_left_cancel₀ hi.1 hc
    rw [← he, eq_sub_of_add_eq' h, sub_div, sample, div_mul_eq_mul_div]

/-- Fixed weighted coefficients follow from finite weighted energy alone.
The transform is first computed to the right of one and then continued. -/
theorem abel_coefficients (hc : Conditions) (hm : ∀ᵐ v ∂μ, v ∈ Icc (0 : ℝ) 1)
    (ha : ∀ᶠ T in atTop, AbelL2 (forwardSmooth μ T) T) (ρ : ZeroZeta) :
    Tendsto (fun T ↦ abelCorr (forwardSmooth μ T) (wave (frequency ρ)) T)
      atTop (𝓝 (coefficient ρ)) :=
  have hn : Tendsto (fun T ↦ negPart μ T (samplePoint T ρ) / T) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr <| squeeze_zero'
      (Eventually.of_forall fun _ ↦ norm_nonneg _)
      ((eventually_ge_atTop (1 : ℝ)).mono fun T hT ↦ by
        have ht := zero_le_one.trans hT
        have hs : (samplePoint T ρ).re ≤ 2 := by
          rw [sample_point_re hc.1]
          linarith [inv_le_one_of_one_le₀ hT]
        rw [norm_div, Complex.norm_of_nonneg ht]
        exact div_le_div_of_nonneg_right (negative_uniform hm ht hs) ht)
      (tendsto_const_nhds.div_atTop tendsto_id)
  by
    have h := (sample_limit hm hc ρ).sub hn
    rw [sub_zero] at h
    exact h.congr' <| (ha.and (eventually_ge_atTop 8)).mono fun T ht ↦
      (abel_sample_eq hc.1 hm ht.1 ht.2 ρ).symm

end Continuation

end SquarefreeMean

namespace SquarefreeMean
section Blaschke

open Set Metric Bornology Asymptotics

/-- The inverse distance from two has the size needed for the regular part of the transform. -/
def zeroWeight (ρ : ZeroZeta) : ℝ := ‖2 - ρ.val‖⁻¹

private def peel (f : ℂ → ℂ) (a z : ℂ) : ℂ :=
  (z - a + 3 / 4) * dslope f a z

private def ScaleBound (f : ℂ → ℂ) : Prop :=
  (∀ z : ℂ, 0 < z.re → DifferentiableAt ℂ f z) ∧
  ∀ z : ℂ, 1 / 8 ≤ z.re → ‖f z‖ ≤ 80

variable {f : ℂ → ℂ} {a z : ℂ}

private lemma peel_diff (hf : ScaleBound f) (ha : a.re = 1 / 2) (hz : 0 < z.re) :
    DifferentiableAt ℂ (peel f a) z :=
  have hop : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const Complex.continuous_re
  have hd : DifferentiableOn ℂ f {w : ℂ | 0 < w.re} :=
    fun w hw ↦ (hf.1 w hw).differentiableWithinAt
  have hp := (Complex.differentiableOn_dslope
    (c := a) (hop.mem_nhds (by change 0 < a.re; linarith))).mpr hd
  ((differentiableAt_id.sub_const a).add_const (3 / 4)).mul
    (hp.differentiableAt (hop.mem_nhds hz))

private lemma peel_square (ha : a.re = 1 / 2) (z : ℂ) :
    ‖z - a + 3 / 4‖ ^ 2 = ‖z - a‖ ^ 2 + 3 / 2 * (z.re - 1 / 8) := by
  norm_num [Complex.sq_norm, Complex.normSq_apply, ha]
  ring

private lemma peel_eq (h : f a = 0) (hz : z ≠ a) :
    peel f a z = (z - a + 3 / 4) * (f z / (z - a)) := by
  rw [peel, dslope_of_ne _ hz, slope_def_field, h, sub_zero]

private lemma peel_far (hf : ScaleBound f) (h : f a = 0)
    (hz : 1 / 8 ≤ z.re) (hr : 1 ≤ ‖z - a‖) : ‖peel f a z‖ ≤ 160 :=
  have hp := zero_lt_one.trans_le hr
  have hb : ‖z - a + 3 / 4‖ ≤ 2 * ‖z - a‖ :=
    (norm_add_le _ _).trans (by rw [norm_div, Complex.norm_ofNat, Complex.norm_ofNat]; linarith)
  by
    rw [peel_eq h (sub_ne_zero.mp (norm_pos_iff.mp hp)), norm_mul, norm_div,
      ← mul_div_assoc, div_le_iff₀ hp]
    exact (mul_le_mul hb (hf.2 z hz) (norm_nonneg _) (by positivity)).trans_eq (by ring)

private lemma peel_bound (hf : ScaleBound f) (ha : a.re = 1 / 2) (h : f a = 0) :
    ScaleBound (peel f a) :=
  let g := fun w : ℂ ↦ peel f a (w + 1 / 8)
  have hd : DiffContOnCl ℂ g {w | 0 < w.re} :=
    DifferentiableOn.diffContOnCl <| by
      rw [Complex.closure_setOfPred_lt_re]
      exact fun w (hw : 0 ≤ w.re) ↦
        ((peel_diff hf ha (z := w + 1 / 8) (by simp; linarith)).comp w
          (differentiableAt_id.add_const _)).differentiableWithinAt
  have hg (w : ℂ) (hw : 0 ≤ w.re) (hr : 1 + ‖1 / 8 - a‖ ≤ ‖w‖) : ‖g w‖ ≤ 160 :=
    peel_far hf h (by simp; linarith) (by
      have hh := norm_sub_le (w + 1 / 8 - a) (1 / 8 - a)
      rw [show w + 1 / 8 - a - (1 / 8 - a) = w by ring] at hh
      linarith)
  have hreal : IsBoundedUnder (· ≤ ·) atTop (fun x : ℝ ↦ ‖g x‖) :=
    isBoundedUnder_of_eventually_le (a := 160) <|
      (eventually_ge_atTop (1 + ‖1 / 8 - a‖)).mono fun x hx ↦
        hg x (by rw [Complex.ofReal_re]; linarith [norm_nonneg (1 / 8 - a)])
          (hx.trans (show x ≤ ‖(x : ℂ)‖ by simpa using Complex.re_le_norm (x : ℂ)))
  have hgrow : g =O[cobounded ℂ ⊓ 𝓟 {z | 0 < z.re}] (fun z ↦ Real.exp (0 * ‖z‖ ^ (1 : ℝ))) :=
    IsBigO.of_bound 160 <| eventually_inf_principal.mpr <|
      ((tendsto_norm_cobounded_atTop (E := ℂ)).eventually_ge_atTop (1 + ‖1 / 8 - a‖)).mono
        fun w hw (hz : 0 < w.re) ↦ by simpa using hg w hz.le hw
  have hi (x : ℝ) : ‖g (x * Complex.I)‖ ≤ 80 :=
    let w : ℂ := x * Complex.I + 1 / 8
    have hw : w.re = 1 / 8 := by simp [w]
    have hn : w ≠ a := fun e ↦ by rw [e] at hw; linarith
    have he : ‖w - a + 3 / 4‖ = ‖w - a‖ :=
      (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by rw [peel_square ha, hw]; ring)
    by
      change ‖peel f a w‖ ≤ 80
      rw [peel_eq h hn, norm_mul, norm_div, he,
        mul_div_cancel₀ _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hn))]
      exact hf.2 w hw.ge
  ⟨fun _ hz ↦ peel_diff hf ha hz, fun w hw ↦ by
    simpa only [g, sub_add_cancel] using
      PhragmenLindelof.right_half_plane_of_bounded_on_real (z := w - 1 / 8)
        hd ⟨1, by norm_num, 0, hgrow⟩ hreal hi (by simp; linarith)⟩

private lemma peel_gain (rh : RiemannHypothesis) (ρ : ZeroZeta) (h : f ρ.val = 0) :
    ‖f 2‖ ^ 2 * (1 + zeroWeight ρ ^ 2) ≤ ‖peel f ρ.val 2‖ ^ 2 :=
  have hn : 2 ≠ ρ.val := fun e ↦ by
    have ht := critical rh ρ
    rw [← e] at ht
    norm_num at ht
  have ht : 0 < ‖2 - ρ.val‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hn)
  by
    rw [peel_eq h hn, norm_mul, norm_div, mul_pow, div_pow, peel_square (critical rh ρ),
      show (2 : ℂ).re = 2 by norm_num, zeroWeight, inv_pow]
    field_simp
    nlinarith [sq_nonneg ‖f 2‖]

private lemma finite_blaschke (rh : RiemannHypothesis) (B : Finset ZeroZeta)
    (hf : ScaleBound f) (hz : ∀ ρ ∈ B, f ρ.val = 0) :
    ‖f 2‖ ^ 2 * (1 + ∑ ρ ∈ B, zeroWeight ρ ^ 2) ≤ 80 ^ 2 := by
  classical
  induction B using Finset.induction_on generalizing f with
  | empty =>
    simpa only [Finset.sum_empty, add_zero, mul_one] using
      pow_le_pow_left₀ (norm_nonneg _) (hf.2 2 (by norm_num)) 2
  | @insert ρ B hr ih =>
    have h := hz ρ (Finset.mem_insert_self _ _)
    have hp := peel_bound hf (critical rh ρ) h
    have hh : ∀ σ ∈ B, peel f ρ.val σ.val = 0 :=
      fun σ hσ ↦ by
        have hn : σ.val ≠ ρ.val := fun e ↦ hr ((Subtype.ext e : σ = ρ) ▸ hσ)
        rw [peel_eq h hn, hz σ (Finset.mem_insert_of_mem hσ), zero_div, mul_zero]
    have hu := ih hp hh
    let S := ∑ σ ∈ B, zeroWeight σ ^ 2
    have hs : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have he : 1 + (zeroWeight ρ ^ 2 + S) ≤ (1 + zeroWeight ρ ^ 2) * (1 + S) := by
      nlinarith [mul_nonneg (sq_nonneg (zeroWeight ρ)) hs]
    rw [Finset.sum_insert hr]
    exact (mul_le_mul_of_nonneg_left he (sq_nonneg _)).trans <| by
      rw [← mul_assoc]
      exact (mul_le_mul_of_nonneg_right (peel_gain rh ρ h) (by positivity)).trans hu

private lemma zeta_scale_bound : ScaleBound zetaScale :=
  ⟨fun z hz ↦
    have hn : z ≠ 0 := fun e ↦ by simp [e] at hz
    (differentiable_riemannZeta₁ z).div (differentiableAt_id.pow 2) (pow_ne_zero _ hn),
    fun _ h ↦ scale_bound h⟩

/-- The reciprocal square weights required by the regular part of the transform
are summable. No quantitative zero-counting input is needed here. -/
theorem summable_zero_weight (rh : RiemannHypothesis) :
    Summable (fun ρ : ZeroZeta ↦ zeroWeight ρ ^ 2) :=
  have h₂ : riemannZeta 2 ≠ 0 := riemannZeta_ne_zero_of_one_le_re (by norm_num)
  have hn : zetaScale 2 ≠ 0 := by
    rw [scale_eq (by norm_num : (2 : ℂ) ≠ 1)]
    exact div_ne_zero (mul_ne_zero (by norm_num) h₂) (by norm_num)
  have hp : 0 < ‖zetaScale 2‖ ^ 2 := pow_pos (norm_pos_iff.mpr hn) _
  summable_of_sum_le (c := 80 ^ 2 / ‖zetaScale 2‖ ^ 2) (fun _ ↦ sq_nonneg _)
    fun B ↦ by
      have h := finite_blaschke rh B zeta_scale_bound (fun ρ _ ↦ by
        rw [scale_eq ρ.property.2.2, ρ.property.1, mul_zero, zero_div])
      rw [le_div_iff₀ hp]
      linarith

end Blaschke

end SquarefreeMean

namespace SquarefreeMean
section Reflection

open Set Metric Bornology Asymptotics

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

private lemma reflected_limit (hc : Conditions) (hm : ∀ᵐ v ∂μ, v ∈ Icc (0 : ℝ) 1) (ρ : ZeroZeta) :
    Tendsto (fun T ↦ reflectedTerm μ T ρ / T) atTop (𝓝 (↑(‖coefficient ρ‖ ^ 2) : ℂ)) :=
  have h := ((multiplier_limit hm (tendsto_const_nhds (x := ρ.val / 2))).const_mul
    (coefficient ρ)).mul ((Complex.continuous_conj.tendsto _).comp (sample_limit hm hc ρ))
  by
    simp only [Function.comp_def, mul_one, Complex.mul_conj, Complex.normSq_eq_norm_sq] at h
    exact h.congr fun T ↦ by
      rw [reflectedTerm, sample, div_mul_eq_mul_div, map_div₀, Complex.conj_ofReal,
        mul_div_assoc]

private lemma right_multiplier (rh : RiemannHypothesis) (hm : ∀ᵐ v ∂μ, v ∈ Icc (0 : ℝ) 1)
    (ht : 1 ≤ T) (ρ : ZeroZeta) : ‖multiplier μ T (samplePoint T ρ)‖ ≤ Real.exp 1 :=
  have hb : ∀ᵐ v ∂μ, ‖twist (samplePoint T ρ) (-(v * Real.exp (-T)))‖ ≤ Real.exp 1 :=
    hm.mono fun v hv ↦ by
      rw [norm_twist, sample_point_re rh, Real.exp_le_exp]
      have h := small_shift (zero_le_one.trans ht) hv
      rw [show 1 / 4 - (1 / 4 + T⁻¹) = -T⁻¹ by ring, neg_mul_neg]
      exact (mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ ht) h.1).trans
        (by rw [one_mul]; exact h.2)
  by simpa [multiplier] using norm_integral_le_of_norm_le_const hb

private lemma left_multiplier (rh : RiemannHypothesis) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (T : ℝ) (ρ : ZeroZeta) : ‖multiplier μ T (ρ.val / 2)‖ ≤ 1 :=
  have hb : ∀ᵐ v ∂μ, ‖twist (ρ.val / 2) (-(v * Real.exp (-T)))‖ ≤ 1 :=
    Eventually.of_forall fun _ ↦ by
      rw [norm_twist, Complex.div_ofNat_re, critical rh]
      norm_num
  by simpa [multiplier] using norm_integral_le_of_norm_le_const hb

private lemma cost_compensation (rh : RiemannHypothesis) (hK : 0 ≤ K) (hL : 1 ≤ L)
    (ht : 0 < T) (hb : 2 * K ≤ T) (ρ : ZeroZeta)
    (hd : ‖multiplier μ T (ρ.val / 2)‖ * ((2 + |ρ.val.im|) / Real.exp T) ≤ L) :
    ‖multiplier μ T (ρ.val / 2)‖ * ratioCost K T ρ ^ 2 ≤ L * Real.exp (2 * K) := by
  let x := 2 + |ρ.val.im|
  have hx : 0 < x := by unfold x; positivity
  rw [ratioCost, sq, ← Real.exp_add]
  by_cases h : Real.log x ≤ T
  · refine mul_le_mul ((left_multiplier rh μ T ρ).trans hL)
      (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (zero_le_one.trans hL)
    rw [← add_div, div_le_iff₀ ht]
    unfold x at h
    nlinarith
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right hd (Real.exp_pos (2 * K)).le)
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    change _ ≤ x / Real.exp T * Real.exp (2 * K)
    rw [show x / Real.exp T = Real.exp (Real.log x - T) by
      rw [Real.exp_sub, Real.exp_log hx], ← Real.exp_add, Real.exp_le_exp, ← add_div,
      div_le_iff₀ ht]
    unfold x at *
    nlinarith [mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr (le_of_not_ge h))]

private lemma sample_distance (rh : RiemannHypothesis) (ht : 8 ≤ T) (ρ : ZeroZeta) :
    ‖ρ.val‖ ≤ 2 * ‖samplePoint T ρ‖ ∧
      ‖2 - ρ.val‖ ≤ 4 * ‖samplePoint T ρ - 1‖ :=
  have ht₀ : 0 < T := by linarith
  have hi : T⁻¹ ≤ 1 / 8 := by
    simpa only [one_div] using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 8) ht
  have hp : 0 < T⁻¹ := inv_pos.mpr ht₀
  have h₁ : ‖ρ.val / 2‖ ≤ ‖samplePoint T ρ‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply,
      samplePoint, ← Complex.ofReal_inv, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.div_ofNat_re, critical rh]
    nlinarith
  have h₂ : (1 : ℝ) / 2 ≤ ‖samplePoint T ρ - 1‖ :=
    have h := Complex.re_le_norm (1 - samplePoint T ρ)
    by
      rw [Complex.sub_re, Complex.one_re, sample_point_re rh, norm_sub_rev] at h
      linarith
  have he : 2 - ρ.val = -2 * (samplePoint T ρ - 1) + 2 * (T : ℂ)⁻¹ := by
    unfold samplePoint
    ring
  by
    rw [norm_div, Complex.norm_ofNat] at h₁
    refine ⟨by linarith, ?_⟩
    rw [he]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, norm_inv,
      Complex.norm_of_nonneg ht₀.le]
    linarith

private lemma transform_growth (hc : Conditions) (ht : 8 ≤ T) (ρ : ZeroZeta)
    (hb : ‖riemannZeta (samplePoint T ρ)‖ ≤
      ratioCost K T ρ * ‖riemannZeta (ρ.val / 2)‖ ∧
      2 / T * ‖deriv riemannZeta ρ.val‖ ≤
        ratioCost K T ρ * ‖riemannZeta (2 * samplePoint T ρ)‖) :
    ‖transform (samplePoint T ρ)‖ / T ≤ ratioCost K T ρ ^ 2 * ‖coefficient ρ‖ := by
  let x := samplePoint T ρ
  have h₀ : 0 < T := by linarith
  have hz : x ≠ 0 := fun h ↦ by
    have hh := (sample_distance hc.1 ht ρ).1
    change ‖ρ.val‖ ≤ 2 * ‖x‖ at hh
    rw [h, norm_zero, mul_zero] at hh
    exact (norm_pos_iff.mpr (zero_ne_zero ρ)).not_ge hh
  have hn : riemannZeta (2 * x) ≠ 0 := fun he ↦ by
    have h := hb.2
    change _ ≤ ratioCost K T ρ * ‖riemannZeta (2 * x)‖ at h
    rw [he, norm_zero, mul_zero] at h
    exact (not_lt.mpr h) (mul_pos (by positivity) (norm_pos_iff.mpr (hc.2.1 ρ)))
  have hp := norm_pos_iff.mpr (zero_ne_zero ρ)
  have hq := norm_pos_iff.mpr (hc.2.1 ρ)
  have hr := norm_pos_iff.mpr hz
  have hs := norm_pos_iff.mpr hn
  have hk : 0 < ratioCost K T ρ := Real.exp_pos _
  have hd := (sample_distance hc.1 ht ρ).1
  have h₁ := mul_le_mul hd hb.2 (by positivity) (by positivity)
  have h₂ : ‖ρ.val‖ * ‖deriv riemannZeta ρ.val‖ ≤
      ‖x‖ * (ratioCost K T ρ * ‖riemannZeta (2 * x)‖) * T := by
    unfold x
    field_simp at h₁
    linarith
  rw [transform, coefficient, norm_div, norm_div, norm_mul, norm_mul]
  change ‖riemannZeta x‖ / (‖x‖ * ‖riemannZeta (2 * x)‖) / T ≤ _
  have hh := mul_le_mul hb.1 h₂ (by positivity) (by positivity)
  field_simp
  linarith

private lemma correction_growth (rh : RiemannHypothesis) (ht : 8 ≤ T) (ρ : ZeroZeta) :
    ‖(riemannZeta 2)⁻¹ / (samplePoint T ρ - 1)‖ / T ≤
      4 * ‖(riemannZeta 2)⁻¹‖ * zeroWeight ρ := by
  have h₀ : 0 < T := by linarith
  have hn : 2 ≠ ρ.val := fun e ↦ by
    have h := critical rh ρ
    rw [← e] at h
    norm_num at h
  have hp := norm_pos_iff.mpr (sub_ne_zero.mpr hn)
  have h₁ := (sample_distance rh ht ρ).2
  have hx : 0 < ‖samplePoint T ρ - 1‖ := by linarith
  rw [norm_div, zeroWeight]
  refine (div_le_self (by positivity) (by linarith : 1 ≤ T)).trans ?_
  field_simp
  linarith [mul_le_mul_of_nonneg_left h₁ (norm_nonneg (1 / riemannZeta 2))]

private lemma corrected_growth (hc : Conditions) (ht : 8 ≤ T) (ρ : ZeroZeta)
    (hb : ‖riemannZeta (samplePoint T ρ)‖ ≤
      ratioCost K T ρ * ‖riemannZeta (ρ.val / 2)‖ ∧
      2 / T * ‖deriv riemannZeta ρ.val‖ ≤
        ratioCost K T ρ * ‖riemannZeta (2 * samplePoint T ρ)‖) :
    ‖corrected (samplePoint T ρ)‖ / T ≤ ratioCost K T ρ ^ 2 * ‖coefficient ρ‖ +
      4 * ‖(riemannZeta 2)⁻¹‖ * zeroWeight ρ := by
  rw [corrected]
  refine (div_le_div_of_nonneg_right (norm_sub_le _ _) (by linarith : 0 ≤ T)).trans ?_
  rw [add_div]
  exact add_le_add (transform_growth hc ht ρ hb) (correction_growth hc.1 ht ρ)

private lemma scalar_domination {a b c d e k q r u w : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hk : 0 ≤ k) (hw : 0 ≤ w) (hu : 0 < u) (ha' : a ≤ 1) (hb' : b ≤ e)
    (hr : a * q ≤ r) (hd' : d / u ≤ q * c + k * w) :
    c * a * (d * b) / u ≤ (r * c ^ 2 + k * (c ^ 2 + w ^ 2)) * e := by
  have h₁ : c * w ≤ c ^ 2 + w ^ 2 := by nlinarith [sq_nonneg (c - w)]
  calc
    _ = c * (a * (d / u)) * b := by ring
    _ ≤ c * (a * (d / u)) * e := mul_le_mul_of_nonneg_left hb' (by positivity)
    _ ≤ c * (a * (q * c + k * w)) * e :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hd' ha) hc) (hb.trans hb')
    _ = (a * q * c ^ 2 + a * (k * (c * w))) * e := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (add_le_add
      (mul_le_mul_of_nonneg_right hr (sq_nonneg _))
      ((mul_le_of_le_one_left (by positivity) ha').trans
        (mul_le_mul_of_nonneg_left h₁ hk))) (hb.trans hb')

private def termBound (K L : ℝ) (ρ : ZeroZeta) : ℝ :=
  (L * Real.exp (2 * K) * ‖coefficient ρ‖ ^ 2 +
    4 * ‖(riemannZeta 2)⁻¹‖ * (‖coefficient ρ‖ ^ 2 + zeroWeight ρ ^ 2)) * Real.exp 1

private lemma termBound_summable (hc : Conditions) (K L : ℝ) : Summable (termBound K L) :=
  ((hc.2.2.mul_left (L * Real.exp (2 * K))).add
    ((hc.2.2.add (summable_zero_weight hc.1)).mul_left
      (4 * ‖(riemannZeta 2)⁻¹‖))).mul_right (Real.exp 1)

/-- Uniform absolute summability on the diagonal, derived from the two
horizontal zeta estimates and a single power of multiplier decay. -/
theorem reflected_domination (hc : Conditions) (hm : ∀ᵐ v ∂μ, v ∈ Icc (0 : ℝ) 1)
    (hz : ShiftBounds) (hd : MultiplierDecay μ) :
    ∃ b : ZeroZeta → ℝ, Summable b ∧
      ∀ᶠ T in atTop, ∀ ρ, ‖reflectedTerm μ T ρ / T‖ ≤ b ρ :=
  hz.elim fun K ⟨hK, hK'⟩ ↦ hd.elim fun L ⟨hL, hL'⟩ ↦
    ⟨termBound K L, termBound_summable hc K L, by
      filter_upwards [hK', hL', eventually_ge_atTop 8, eventually_ge_atTop (2 * K)]
        with T h₁ h₂ h₃ h₄ ρ
      have ht : 0 < T := by linarith
      rw [reflectedTerm, norm_div, Complex.norm_of_nonneg ht.le, norm_mul, norm_mul,
        Complex.norm_conj, norm_mul, termBound]
      exact scalar_domination (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
        (by positivity) (by unfold zeroWeight; positivity) ht
        (left_multiplier hc.1 μ T ρ) (right_multiplier hc.1 hm (by linarith) ρ)
        (cost_compensation hc.1 hK hL ht h₄ ρ (h₂ ρ))
        (corrected_growth hc h₃ ρ (h₁ ρ))⟩

/-- Passage from the reflected series to the sum of squared residues. -/
theorem reflected_sum_limit (hc : Conditions) (hm : ∀ᵐ v ∂μ, v ∈ Icc (0 : ℝ) 1)
    (hz : ShiftBounds) (hd : MultiplierDecay μ) :
    Tendsto (fun T ↦ (∑' ρ, reflectedTerm μ T ρ).re / T)
      atTop (𝓝 (∑' ρ, ‖coefficient ρ‖ ^ 2)) :=
  (reflected_domination hc hm hz hd).elim fun _ ⟨h₁,h₂⟩ ↦
    have ht := tendsto_tsum_of_dominated_convergence
      (f := fun T ρ ↦ reflectedTerm μ T ρ / T) h₁ (reflected_limit hc hm) h₂
    by
      simpa only [Function.comp_def, tsum_div_const, ← Complex.ofReal_tsum,
        Complex.div_ofReal_re, Complex.ofReal_re] using!
        (Complex.continuous_re.tendsto _).comp ht

/-- Equation (9) from the contour identity with a bounded remainder. -/
theorem reflected_energy (hc : Conditions) (hm : ∀ᵐ v ∂μ, v ∈ Icc (0 : ℝ) 1)
    (hz : ShiftBounds) (hd : MultiplierDecay μ) (hi : ReflectedIdentity μ) :
    Tendsto (fun T ↦ abelMean (forwardSmooth μ T) T) atTop
      (𝓝 (∑' ρ, ‖coefficient ρ‖ ^ 2)) :=
  hi.elim fun C hC ↦
    have he : Tendsto (fun T ↦ abelMean (forwardSmooth μ T) T -
        (∑' ρ, reflectedTerm μ T ρ).re / T) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr <| squeeze_zero'
        (Eventually.of_forall fun _ ↦ norm_nonneg _)
        ((hC.and (eventually_gt_atTop 0)).mono fun T ht ↦ by
          simp only [abelMean, ← sub_div, Real.norm_eq_abs, abs_div, abs_of_pos ht.2]
          exact div_le_div_of_nonneg_right ht.1.2 ht.2.le)
        (tendsto_const_nhds.div_atTop tendsto_id)
    by simpa only [sub_add_cancel, zero_add] using!
      he.add (reflected_sum_limit hc hm hz hd)

/-- Removal of the approximation assumption in favor of explicit
bounds and a contour formula for an actual convolution. -/
theorem approximation_from_reflection (hc : Conditions)
    (hm : ∀ᵐ v ∂μ, v ∈ Icc (0 : ℝ) 1) (hz : ShiftBounds)
    (hd : MultiplierDecay μ) (hi : ReflectedIdentity μ) :
    SmoothedApproximation (forwardSmooth μ) :=
  have ha := hi.elim fun _ h ↦ h.mono fun _ ht ↦ ht.1
  have hw := weighted_tail_of_coefficients hc.1 ha (reflected_energy hc hm hz hd hi)
    (abel_coefficients hc hm ha)
  ⟨smooth_local hm, forward_error_limit hm, (Eventually.of_forall hw).frequently⟩

/-- An intermediate reduction for the sufficient direction. -/
def ReflectionInput : Prop :=
  ShiftBounds ∧ ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧
    (∀ᵐ v ∂μ, v ∈ Icc (0 : ℝ) 1) ∧ MultiplierDecay μ ∧ ReflectedIdentity μ

private lemma approximation_exists (hc : Conditions) (h : ReflectionInput) :
    ∃ H, SmoothedApproximation H :=
  h.2.elim fun μ ⟨hp,hm,hd,hi⟩ ↦
    letI := hp
    ⟨forwardSmooth μ, approximation_from_reflection hc hm h.1 hd hi⟩

/-- Under the explicit sufficient inputs, Theorem 1, with the lower
bound and divergence already unconditional in squarefree_obstruction. -/
theorem criterion_from_reflection (ha : Conditions → ReflectionInput) :
    (Conditions → Tendsto logMean atTop (𝓝 (∑' ρ, ‖coefficient ρ‖ ^ 2))) ∧
    (¬ Conditions → Tendsto logMean atTop atTop) ∧
    (∀ X : ℕ → ℝ, Tendsto X atTop atTop → ∀ C : ℝ,
      (∃ᶠ j in atTop, logMean (X j) ≤ C) →
        Conditions ∧ Tendsto logMean atTop (𝓝 (∑' ρ, ‖coefficient ρ‖ ^ 2))) :=
  have hfin (hc : Conditions) :=
    (approximation_exists hc (ha hc)).elim fun _ h ↦ finite_logarithmic_limit hc.1 hc.2.2 h
  have hdiv := squarefree_obstruction.2
  ⟨hfin, hdiv, fun _ hx C hb ↦
    have hc : Conditions := not_not.mp fun hn ↦ hb <|
      (((hdiv hn).comp hx).eventually (eventually_gt_atTop C)).mono fun _ h ↦ not_le.mpr h
    ⟨hc, hfin hc⟩⟩

/-- Equation (11) under the sufficient inputs alone. -/
theorem residual_from_reflection (hc : Conditions) (hi : ReflectionInput) (B : Finset ZeroZeta) :
    Tendsto (fun T ↦ meanSquare (signal - poly frequency coefficient B) 0 T) atTop
      (𝓝 ((∑' ρ, ‖coefficient ρ‖ ^ 2) - ∑ ρ ∈ B, ‖coefficient ρ‖ ^ 2)) :=
  (approximation_exists hc hi).elim fun H ha ↦
    tendsto_iff_seq_tendsto.mpr fun U hU ↦
      have h₀ : 0 ≤ total := tsum_nonneg fun _ ↦ sq_nonneg _
      have h : Tendsto (fun j ↦ meanSquare signal 0 (U j)) atTop (𝓝 total) :=
        have hm := ((root_mean_limit hc.1 hc.2.2 ha).comp hU).pow 2
        have hv : Tendsto (fun j ↦ (√(meanSquare signal 0 (U j))) ^ 2) atTop (𝓝 total) := by
          simpa only [Real.sq_sqrt h₀] using! hm
        hv.congr' ((hU.eventually (eventually_gt_atTop 0)).mono fun j hj ↦
          Real.sq_sqrt (mean_nonneg signal (x := 0) (y := U j) (by simpa)))
      have hb : BoundedMeans U :=
        ⟨total + 1, (h.eventually_lt_const (lt_add_one _)).mono fun _ hx ↦ hx.le⟩
      have hd := projection_limit signal_localL2 (zero_left hU) (injective_frequency hc.1) B
        (fun i _ ↦ fourier_from_means hU hb i)
      by simpa only [sub_sub_cancel] using! h.sub hd

end Reflection

end SquarefreeMean

namespace SquarefreeMean
section LogDisk

open Set Metric Bornology Asymptotics

private lemma normalized_log {g : ℂ → ℂ} {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hd : DifferentiableOn ℂ g (ball c R)) (hn : ∀ z ∈ ball c R, g z ≠ 0) :
    ∃ u : ℂ → ℂ, u c = 0 ∧ DifferentiableOn ℂ u (ball c R) ∧
      ∀ z ∈ ball c R, g z = g c * Complex.exp (u z) := by
  have hi := (hd.analyticOnNhd isOpen_ball).deriv.differentiableOn.div hd hn
  obtain ⟨u,h0,hu⟩ := hi.isExactOn_ball.with_val_at c 0
  have hh (z : ℂ) (hz : z ∈ ball c R) :
      HasDerivAt (fun w ↦ g w * Complex.exp (-u w)) 0 z := by
    have h := (hd.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt.mul
      (hu z hz).neg.cexp
    have hh := hn z hz
    rw [Pi.div_apply] at h
    convert h using 1
    field_simp
    ring
  refine ⟨u, h0, fun z hz ↦ (hu z hz).differentiableAt.differentiableWithinAt, fun z hz ↦ ?_⟩
  have h := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball c R).isPreconnected
    (fun z hz ↦ (hh z hz).differentiableAt.differentiableWithinAt)
    (fun z hz ↦ (hh z hz).deriv)
    hz (mem_ball_self hR)
  simpa only [h0, neg_zero, Complex.exp_zero, mul_one, Complex.exp_neg,
    ← div_eq_mul_inv, div_eq_iff (Complex.exp_ne_zero _)] using h

private lemma disk_log_upper {u : ℂ → ℂ} {c : ℂ} {R M : ℝ} (hR : 0 < R) (hM : 0 < M)
    (hd : DifferentiableOn ℂ u (ball c R)) (hb : ∀ z ∈ ball c R, (u z - u c).re ≤ M)
    {z : ℂ} (hz : ‖z - c‖ < R) :
    ‖u z - u c‖ ≤ 2 * M * ‖z - c‖ / (R - ‖z - c‖) :=
  let f := fun w ↦ u (w + c) - u c
  have hm : MapsTo (fun w ↦ w + c) (ball 0 R) (ball c R) :=
    fun w hw ↦ by simpa [mem_ball, dist_eq_norm] using hw
  have hf : DifferentiableOn ℂ f (ball 0 R) :=
    (hd.comp (differentiable_id.add_const c).differentiableOn hm).sub_const _
  by
    simpa only [f, sub_add_cancel] using
      Complex.borelCaratheodory_zero hM hf (fun _ hw ↦ hb _ (hm hw)) hR
        (mem_ball_zero_iff.mpr hz) (by simp [f])

private lemma disk_log_diff {u : ℂ → ℂ} {c : ℂ} {M : ℝ} (hM : 0 < M)
    (hd : DifferentiableOn ℂ u (ball c (15 / 8))) (h0 : u c = 0)
    (hb : ∀ z ∈ ball c (15 / 8), (u z).re ≤ M)
    {z w : ℂ} (hz : ‖z - c‖ ≤ 7 / 4) (hw : ‖w - z‖ ≤ 1 / 16) :
    ‖u w - u z‖ ≤ 928 * M * ‖w - z‖ :=
  have h₁ : ‖u z‖ ≤ 28 * M := by
    have h := disk_log_upper (by norm_num) hM hd (fun x hx ↦ by
      rw [h0, sub_zero]; exact hb x hx) (z := z) (by linarith)
    rw [h0, sub_zero] at h
    exact h.trans (by rw [div_le_iff₀ (by linarith : 0 < 15 / 8 - ‖z - c‖)]; nlinarith)
  have hi : ball z (1 / 8) ⊆ ball c (15 / 8) :=
    fun x hx ↦ by
      rw [mem_ball, dist_eq_norm] at hx ⊢
      have hh := norm_add_le (x - z) (z - c)
      rw [sub_add_sub_cancel] at hh
      linarith
  have hj : ∀ x ∈ ball z (1 / 8), (u x - u z).re ≤ 29 * M :=
    fun x hx ↦ by
      rw [Complex.sub_re]
      linarith [hb x (hi hx), neg_le_abs (u z).re, Complex.abs_re_le_norm (u z)]
  (disk_log_upper (by norm_num) (by positivity) (hd.mono hi) hj (z := w) (by linarith)).trans
    (by
      rw [div_le_iff₀ (by linarith : 0 < 1 / 8 - ‖w - z‖)]
      nlinarith [mul_nonneg (mul_nonneg hM.le (norm_nonneg (w - z)))
        (sub_nonneg.mpr hw)])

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
  obtain ⟨u,h0,hu,he⟩ := normalized_log (by norm_num) hd hn
  have hp := norm_pos_iff.mpr (hn c (mem_ball_self (by norm_num)))
  have hh (x : ℂ) (hx : x ∈ ball c (15 / 8)) : (u x).re ≤ M := by
    have h := hb x hx
    rw [he x hx, norm_mul, Complex.norm_exp] at h
    exact Real.exp_le_exp.mp (le_of_mul_le_mul_left h hp)
  have h := disk_log_diff hM hu h0 hh hz hw
  have hr := (Complex.abs_re_le_norm _).trans h
  rw [Complex.sub_re, abs_le] at hr
  have hz' : z ∈ ball c (15 / 8) := by rw [mem_ball, dist_eq_norm]; linarith
  have hw' : w ∈ ball c (15 / 8) := by
    rw [mem_ball, dist_eq_norm]
    have hi := norm_add_le (w - z) (z - c)
    rw [sub_add_sub_cancel] at hi
    linarith
  rw [he z hz', he w hw', norm_mul, norm_mul, Complex.norm_exp, Complex.norm_exp]
  constructor
  · rw [mul_left_comm (Real.exp _), ← Real.exp_add]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hp.le
  · rw [mul_left_comm (Real.exp _), ← Real.exp_add]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hp.le

end LogDisk

end SquarefreeMean

namespace SquarefreeMean
section DiskPeel

open Set Metric Bornology Asymptotics

private def localProduct (B : Finset ℂ) (z : ℂ) : ℂ := ∏ a ∈ B, ((z - a) / 4)

private def discCenter (t : ℝ) : ℂ := 2 + t * Complex.I

private lemma center_re (t : ℝ) : (discCenter t).re = 2 := by simp [discCenter]

private lemma center_lower : ∃ C : ℝ, 0 < C ∧
    ∀ z : ℂ, z.re = 2 → 1 ≤ C * ‖riemannZeta z‖ := by
  let a := fun n : ℕ ↦ (ArithmeticFunction.moebius n : ℂ)
  let C := ∑' n, ‖LSeries.term a 2 n‖
  have h (z : ℂ) (hz : z.re = 2) : 1 ≤ C * ‖riemannZeta z‖ := by
    have hs : 1 < z.re := by linarith
    have he : LSeries 1 z * LSeries a z = 1 := LSeries_one_mul_Lseries_moebius hs
    have hi : Summable (LSeries.term a z) := ArithmeticFunction.LSeriesSummable_moebius_iff.mpr hs
    have hle : ‖LSeries a z‖ ≤ C :=
      (norm_tsum_le_tsum_norm hi.norm).trans_eq <| tsum_congr fun n ↦ by
        rw [LSeries.norm_term_eq, LSeries.norm_term_eq, hz, show (2 : ℂ).re = 2 by norm_num]
    rw [← LSeries_one_eq_riemannZeta hs, mul_comm]
    exact (by rw [← norm_mul, he, norm_one] : (1 : ℝ) ≤ ‖LSeries 1 z‖ * ‖LSeries a z‖).trans
      (mul_le_mul_of_nonneg_left hle (norm_nonneg _))
  refine ⟨C, ?_, h⟩
  have h₂ := h 2 (by norm_num)
  exact pos_of_mul_pos_left (zero_lt_one.trans_le h₂) (norm_nonneg _)

private lemma scale_center_lower {C : ℝ} (hC : 0 < C)
    (hl : ∀ z : ℂ, z.re = 2 → 1 ≤ C * ‖riemannZeta z‖)
    {c : ℂ} (hc : c.re = 2) :
    1 ≤ C * ‖c‖ ^ 2 * ‖zetaScale c‖ := by
  have h0 : c ≠ 0 := fun e ↦ by norm_num [e] at hc
  have h1 : c ≠ 1 := fun e ↦ by norm_num [e] at hc
  have hp : 1 ≤ ‖c - 1‖ := by
    have h := Complex.re_le_norm (c - 1)
    rw [Complex.sub_re, Complex.one_re, hc] at h
    linarith
  rw [scale_eq h1, norm_div, norm_mul, norm_pow, mul_assoc,
    mul_div_cancel₀ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr h0))]
  exact (hl c hc).trans (mul_le_mul_of_nonneg_left
    (le_mul_of_one_le_left (norm_nonneg _) hp) hC.le)

private lemma inner_ball {c z : ℂ} (hc : c.re = 2) (hz : z ∈ ball c (15 / 8)) : 1 / 8 < z.re := by
  have h : (c - z).re < 15 / 8 := (Complex.re_le_norm _).trans_lt
    (by rw [← dist_eq_norm, dist_comm]; exact hz)
  rw [Complex.sub_re, hc] at h
  linarith

private lemma grow_at_center {f : ℂ → ℂ} {a c : ℂ} (ha : a.re = 1 / 2)
    (hc : c.re = 2) (hr : ‖c - a‖ ≤ 2) (h : f a = 0) :
    (9 / 8) * ‖f c‖ ≤ ‖peel f a c‖ :=
  have hn : c ≠ a := fun e ↦ by rw [e] at hc; linarith
  have hp := norm_pos_iff.mpr (sub_ne_zero.mpr hn)
  have hs : 9 / 8 * ‖c - a‖ ≤ ‖c - a + 3 / 4‖ := by
    refine (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp ?_
    rw [peel_square ha, hc]
    nlinarith
  by
    rw [peel_eq h hn, norm_mul, norm_div, ← mul_div_assoc, le_div_iff₀ hp,
      mul_right_comm]
    exact mul_le_mul_of_nonneg_right hs (norm_nonneg _)

private lemma peel_relation {f : ℂ → ℂ} {a z : ℂ} (h : f a = 0) (ha : a.re = 1 / 2)
    (hz : 1 / 8 < z.re) :
    f z = (z - a) / 4 * (peel f a z * (4 / (z - a + 3 / 4))) :=
  have hn : z - a + 3 / 4 ≠ 0 := fun e ↦ by
    have h' := congrArg Complex.re e
    norm_num [ha] at h'
    linarith
  if e : z = a then by rw [e, h, sub_self, zero_div, zero_mul]
  else by
    rw [peel_eq h e]
    have hm := sub_ne_zero.mpr e
    have hp : (z - a) * 4 + 3 ≠ 0 := fun he ↦ hn (by linear_combination he / 4)
    field_simp

private lemma local_factorization (B : Finset ℂ) {f : ℂ → ℂ} {c : ℂ} (hc : c.re = 2)
    (hf : ScaleBound f)
    (hz : ∀ a ∈ B, a.re = 1 / 2 ∧ ‖c - a‖ ≤ 2 ∧ f a = 0) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball c (15 / 8)) ∧ ‖f c‖ ≤ ‖g c‖ ∧
      (∀ z ∈ ball c (15 / 8), ‖g z‖ * ‖f c‖ ^ 24 ≤ 80 ^ 25) ∧
      ∀ z ∈ ball c (15 / 8), f z = localProduct B z * g z := by
  classical
  induction B using Finset.induction_on generalizing f with
  | empty =>
    refine ⟨f, fun z h ↦ (hf.1 z (by linarith [inner_ball hc h])).differentiableWithinAt,
      le_rfl, fun z h ↦ ?_, fun z _ ↦ by simp [localProduct]⟩
    exact (mul_le_mul (hf.2 z (inner_ball hc h).le)
      (pow_le_pow_left₀ (norm_nonneg _) (hf.2 c (by linarith)) _)
      (by positivity) (by norm_num)).trans_eq (by norm_num)
  | @insert a B ha ih =>
    obtain ⟨ha₁,ha₂,ha₃⟩ := hz a (Finset.mem_insert_self _ _)
    have hp := peel_bound hf ha₁ ha₃
    have ht := grow_at_center ha₁ hc ha₂ ha₃
    obtain ⟨g,hd,hg,hb,he⟩ := ih hp (fun b h ↦ by
      obtain ⟨h₁,h₂,h₃⟩ := hz b (Finset.mem_insert_of_mem h)
      have hn : b ≠ a := fun e ↦ ha (e ▸ h)
      exact ⟨h₁,h₂, by rw [peel_eq ha₃ hn, h₃, zero_div, mul_zero]⟩)
    have hn (z : ℂ) (h : z ∈ ball c (15 / 8)) : 3 / 8 ≤ ‖z - a + 3 / 4‖ := by
      have h' := Complex.re_le_norm (z - a + 3 / 4)
      norm_num [ha₁] at h'
      linarith [inner_ball hc h]
    have hj : DifferentiableOn ℂ (fun z ↦ (4 : ℂ) / (z - a + 3 / 4)) (ball c (15 / 8)) :=
      fun z h ↦ ((differentiableAt_const (4 : ℂ)).div
        ((differentiableAt_id.sub_const a).add_const (3 / 4))
        (norm_pos_iff.mp (by change 0 < ‖z - a + 3 / 4‖; linarith [hn z h]))).differentiableWithinAt
    refine ⟨fun z ↦ g z * (4 / (z - a + 3 / 4)), hd.mul hj, ?_, ?_, ?_⟩
    · have hu : ‖c - a + 3 / 4‖ ≤ 4 :=
        (norm_add_le _ _).trans (by rw [norm_div, Complex.norm_ofNat, Complex.norm_ofNat]; linarith)
      have hl := hn c (mem_ball_self (by norm_num))
      rw [norm_mul, norm_div, Complex.norm_ofNat]
      exact (show ‖f c‖ ≤ ‖g c‖ by linarith [norm_nonneg (f c)]).trans
        (le_mul_of_one_le_right (norm_nonneg _) ((one_le_div (by linarith)).mpr hu))
    · intro z h
      have h₁ : 4 / ‖z - a + 3 / 4‖ ≤ (9 / 8 : ℝ) ^ 24 := by
        have hh := hn z h
        rw [div_le_iff₀ (by linarith : 0 < ‖z - a + 3 / 4‖)]
        norm_num
        linarith
      rw [norm_mul, norm_div, Complex.norm_ofNat, mul_assoc]
      refine le_trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)) (hb z h)
      exact (mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ ‖f c‖ ^ 24)).trans
        (by rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) ht _)
    · intro z h
      rw [peel_relation ha₃ ha₁ (inner_ball hc h), he z h, localProduct, localProduct,
        Finset.prod_insert ha]
      ring

end DiskPeel

end SquarefreeMean

namespace SquarefreeMean
section LocalZeta

open Set Metric Bornology Asymptotics

private lemma zeta_scale_one : zetaScale 1 ≠ 0 := by
  rw [zetaScale, regular_continuation (by simp : 0 < (1 : ℂ).re)]
  simp [regular]

private lemma zeta_scale_at_zero {z : ℂ} (h0 : z ≠ 0) (h1 : z ≠ 1) (hz : riemannZeta z = 0) :
    deriv zetaScale z = (z - 1) / z ^ 2 * deriv riemannZeta z :=
  have hd : DifferentiableAt ℂ (fun s ↦ (s - 1) / s ^ 2) z := by
    fun_prop (disch := positivity)
  have he : zetaScale =ᶠ[𝓝 z] (fun s ↦ (s - 1) / s ^ 2 * riemannZeta s) :=
    (eventually_ne_nhds h1).mono fun s h ↦ by simp only [scale_eq h, div_mul_eq_mul_div]
  by
    rw [((hd.hasDerivAt.mul (differentiableAt_riemannZeta h1).hasDerivAt).congr_of_eventuallyEq
      he).deriv, hz, mul_zero, zero_add]

private lemma local_deriv {z : ℂ} {B : Finset ℂ} (hz : z ∈ B) {g : ℂ → ℂ}
    (hd : DifferentiableAt ℂ g z)
    (he : zetaScale =ᶠ[𝓝 z] (fun w ↦ localProduct B w * g w)) :
    deriv zetaScale z = (localProduct (B.erase z) z * g z) / 4 := by
  let q := fun w ↦ localProduct (B.erase z) w * g w
  have hi : DifferentiableAt ℂ q z := by
    unfold q localProduct
    fun_prop
  have h : zetaScale =ᶠ[𝓝 z] (fun w ↦ ((w - z) / 4) * q w) :=
    he.mono fun w hw ↦ by
      unfold q
      simp only [hw, localProduct, ← Finset.mul_prod_erase B _ hz, mul_assoc]
  rw [((((hasDerivAt_id' z).sub_const z).div_const 4).mul hi.hasDerivAt
    |>.congr_of_eventuallyEq h).deriv]
  simp only [sub_self, zero_div, zero_mul, add_zero, q]
  ring

private lemma local_zeros {c : ℂ} (hc : c.re = 2) (rh : RiemannHypothesis) :
    ∃ B : Finset ℂ, (∀ a ∈ B, a.re = 1 / 2 ∧ ‖c - a‖ ≤ 2 ∧ zetaScale a = 0) ∧
      ∀ z ∈ ball c (15 / 8), zetaScale z = 0 → z ∈ B := by
  classical
  let H := (isCompact_closedBall c (15 / 8)).inter_riemannZetaZeros_finite
  refine ⟨H.toFinset, ?_, ?_⟩
  · intro a ha
    have h := H.mem_toFinset.mp ha
    have he : ‖c - a‖ ≤ 15 / 8 := by rw [← dist_eq_norm, dist_comm]; exact h.1
    have hr := (Complex.re_le_norm _).trans he
    rw [Complex.sub_re, hc] at hr
    have hz : riemannZeta a = 0 := h.2
    have h1 : a ≠ 1 := fun e ↦ riemannZeta_one_ne_zero (e ▸ hz)
    refine ⟨rh _ hz (pos_nontrivial (by linarith)) h1, by linarith, ?_⟩
    rw [scale_eq h1, hz, mul_zero, zero_div]
  · intro z hz he
    have h1 : z ≠ 1 := fun e ↦ zeta_scale_one (e ▸ he)
    have h0 : z ≠ 0 := fun e ↦ by
      have hh := inner_ball hc hz
      norm_num [e] at hh
    rw [scale_eq h1, div_eq_zero_iff] at he
    have hh := (mul_eq_zero.mp (he.resolve_right (pow_ne_zero _ h0))).resolve_left
      (sub_ne_zero.mpr h1)
    exact H.mem_toFinset.mpr ⟨ball_subset_closedBall hz, hh⟩

private lemma removed_nonzero (hs : SimpleZeros) {c : ℂ} (hc : c.re = 2)
    {B : Finset ℂ} (hz : ∀ z ∈ ball c (15 / 8), zetaScale z = 0 → z ∈ B)
    {g : ℂ → ℂ} (hd : DifferentiableOn ℂ g (ball c (15 / 8)))
    (he : ∀ z ∈ ball c (15 / 8), zetaScale z = localProduct B z * g z) :
    ∀ z ∈ ball c (15 / 8), g z ≠ 0 := fun z h h0 ↦ by
  have hf : zetaScale z = 0 := by rw [he z h, h0, mul_zero]
  have hu := local_deriv (hz z h hf) (hd.differentiableAt (isOpen_ball.mem_nhds h))
    ((isOpen_ball.eventually_mem h).mono fun w hw ↦ he w hw)
  have h1 : z ≠ 1 := fun e ↦ zeta_scale_one (e ▸ hf)
  have hr : 0 < z.re := by linarith [inner_ball hc h]
  have hn : z ≠ 0 := fun e ↦ by simp [e] at hr
  rw [scale_eq h1, div_eq_zero_iff] at hf
  have hh := (mul_eq_zero.mp (hf.resolve_right (pow_ne_zero _ hn))).resolve_left
    (sub_ne_zero.mpr h1)
  rw [h0, mul_zero, zero_div, zeta_scale_at_zero hn h1 hh] at hu
  exact mul_ne_zero (div_ne_zero (sub_ne_zero.mpr h1) (pow_ne_zero _ hn))
    (hs (toZero z hh hr)) hu

private def logConstant (C : ℝ) : ℝ := 25 * (2 + |Real.log (80 * C)| / Real.log 2)

private lemma logConstant_pos (C : ℝ) : 0 < logConstant C := by
  unfold logConstant
  have hp := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  positivity

private lemma logConstant_bound {C H : ℝ} (hC : 0 < C) (hH : 2 ≤ H) :
    (80 * (C * H ^ 2)) ^ 25 ≤ Real.exp (logConstant C * Real.log H) := by
  have hp : 0 < H := by linarith
  rw [← Real.log_le_iff_le_exp (by positivity), Real.log_pow, ← mul_assoc, Real.log_mul
    (by positivity) (by positivity), Real.log_pow]
  have ht := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have h := mul_le_mul_of_nonneg_left (Real.log_le_log (by norm_num : (0 : ℝ) < 2) hH)
    (by positivity : 0 ≤ |Real.log (80 * C)| / Real.log 2)
  rw [div_mul_cancel₀ _ ht.ne'] at h
  unfold logConstant
  push_cast
  linarith [le_abs_self (Real.log (80 * C))]

private lemma local_ratio_bound {C H : ℝ} (hC : 0 < C)
    (hl : ∀ z : ℂ, z.re = 2 → 1 ≤ C * ‖riemannZeta z‖) (hH : 2 ≤ H)
    {c : ℂ} (hc : c.re = 2) (ht : ‖c‖ ≤ H)
    {g : ℂ → ℂ} (hg : ‖zetaScale c‖ ≤ ‖g c‖)
    (hb : ∀ z ∈ ball c (15 / 8), ‖g z‖ * ‖zetaScale c‖ ^ 24 ≤ 80 ^ 25) :
    ∀ z ∈ ball c (15 / 8), ‖g z‖ ≤ ‖g c‖ * Real.exp (logConstant C * Real.log H) :=
  have hh : 1 ≤ C * H ^ 2 * ‖zetaScale c‖ :=
    (scale_center_lower hC hl hc).trans <| mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ht 2) hC.le) (norm_nonneg _)
  fun z hz ↦ by
    have hu : 1 ≤ (C * H ^ 2 * ‖zetaScale c‖) ^ 25 := one_le_pow₀ hh
    calc
      ‖g z‖ ≤ ‖g z‖ * (C * H ^ 2 * ‖zetaScale c‖) ^ 25 :=
        le_mul_of_one_le_right (norm_nonneg _) hu
      _ = ‖zetaScale c‖ * ((‖g z‖ * ‖zetaScale c‖ ^ 24) * (C * H ^ 2) ^ 25) := by ring
      _ ≤ ‖g c‖ * (80 ^ 25 * (C * H ^ 2) ^ 25) :=
        mul_le_mul hg (mul_le_mul_of_nonneg_right (hb z hz) (by positivity))
          (by positivity) (norm_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_left (by rw [← mul_pow]; exact logConstant_bound hC hH)
          (norm_nonneg _)

end LocalZeta

end SquarefreeMean

namespace SquarefreeMean
section Comparison

open Set Metric Bornology Asymptotics

private lemma horizontal_sq (z a : ℂ) (d : ℝ) :
    ‖z + d - a‖ ^ 2 = ‖z - a‖ ^ 2 + d * (2 * (z.re - a.re) + d) := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.sub_re,
    Complex.add_im, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

private lemma product_mono (B : Finset ℂ) {s z : ℂ}
    (h : ∀ a ∈ B, ‖s - a‖ ≤ ‖z - a‖) :
    ‖localProduct B s‖ ≤ ‖localProduct B z‖ := by
  rw [localProduct, localProduct, norm_prod, norm_prod]
  exact Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun a ha ↦ by
    rw [norm_div, norm_div]
    exact div_le_div_of_nonneg_right (h a ha) (norm_nonneg _)

private lemma center_distance {s : ℂ} (hs : s.re = 1 / 4 ∨ s.re = 1 / 2) :
    ‖s - discCenter s.im‖ ≤ 7 / 4 := by
  refine (sq_le_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 7 / 4)).mp ?_
  rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, center_re, Complex.sub_im]
  rcases hs with h | h <;> norm_num [h, discCenter]

private lemma center_size (s : ℂ) : ‖discCenter s.im‖ ≤ 2 + |s.im| := by
  unfold discCenter
  refine (norm_add_le _ _).trans ?_
  simp

private lemma shift_variation (rh : RiemannHypothesis) (hsimp : SimpleZeros) {C H : ℝ} (hC : 0 < C)
    (hl : ∀ z : ℂ, z.re = 2 → 1 ≤ C * ‖riemannZeta z‖)
    {s : ℂ} (hs : s.re = 1 / 4 ∨ s.re = 1 / 2) (hH : 2 + |s.im| ≤ H)
    {d : ℝ} (hd : 0 < d) (hd' : d ≤ 1 / 16) :
    let E := Real.exp (928 * (logConstant C * Real.log H) * d)
    (s.re = 1 / 4 → ‖zetaScale (s + d)‖ ≤ E * ‖zetaScale s‖) ∧
    (riemannZeta s = 0 → d * ‖deriv zetaScale s‖ ≤ E * ‖zetaScale (s + d)‖) := by
  classical
  let c := discCenter s.im
  let w := s + (d : ℂ)
  let E := Real.exp (928 * (logConstant C * Real.log H) * d)
  have h₂ := center_re s.im
  have h₀ : 2 ≤ H := by linarith [abs_nonneg s.im]
  obtain ⟨B,hB,hz⟩ := local_zeros h₂ rh
  obtain ⟨g,hg,hg₁,hg₂,he⟩ := local_factorization B h₂ zeta_scale_bound hB
  have hv := removed_nonzero hsimp h₂ hz hg he
  have hm : 0 < logConstant C * Real.log H :=
    mul_pos (logConstant_pos _) (Real.log_pos (by linarith))
  have hb := local_ratio_bound hC hl h₀ h₂ ((center_size s).trans hH) hg₁ hg₂
  have hdist := center_distance hs
  have hw : ‖w - s‖ = d := by rw [show w - s = (d : ℂ) by unfold w; ring,
    Complex.norm_of_nonneg hd.le]
  have hg' := disk_ratio hm hg hv hb hdist (w := w) (hw.le.trans hd')
  rw [hw] at hg'
  have hu : s ∈ ball c (15 / 8) := by rw [mem_ball, dist_eq_norm]; unfold c; linarith
  have hu' : w ∈ ball c (15 / 8) := by
    have h := norm_add_le (w - s) (s - c)
    rw [sub_add_sub_cancel, hw] at h
    rw [mem_ball, dist_eq_norm]
    change ‖s - c‖ ≤ 7 / 4 at hdist
    linarith
  constructor
  · intro hr
    have hp : ‖localProduct B w‖ ≤ ‖localProduct B s‖ :=
      product_mono B fun a ha ↦ by
        refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
        unfold w
        rw [horizontal_sq, hr, (hB a ha).1]
        nlinarith
    change ‖zetaScale w‖ ≤ E * ‖zetaScale s‖
    rw [he w hu', he s hu, norm_mul, norm_mul, mul_left_comm]
    exact mul_le_mul hp hg'.1 (norm_nonneg _) (norm_nonneg _)
  · intro hr
    have hs' : s.re = 1 / 2 :=
      critical rh (toZero s hr (by rcases hs with h | h <;> linarith))
    have hi : s ∈ B := hz s hu (by
      have hn : s ≠ 1 := fun e ↦ by norm_num [e] at hs'
      rw [scale_eq hn, hr, mul_zero, zero_div])
    have hp : ‖localProduct (B.erase s) s‖ ≤ ‖localProduct (B.erase s) w‖ :=
      product_mono _ fun a ha ↦ by
        refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
        unfold w
        rw [horizontal_sq, hs', (hB a (Finset.mem_of_mem_erase ha)).1]
        nlinarith
    have hj := local_deriv hi (hg.differentiableAt (isOpen_ball.mem_nhds hu))
      ((isOpen_ball.eventually_mem hu).mono fun x hx ↦ he x hx)
    change d * ‖deriv zetaScale s‖ ≤ E * ‖zetaScale w‖
    rw [hj, he w hu']
    unfold localProduct
    rw [← Finset.mul_prod_erase _ _ hi, norm_div, norm_mul,
      norm_mul, norm_mul, norm_div, hw, Complex.norm_ofNat]
    have hk : ‖localProduct (B.erase s) s‖ * ‖g s‖ ≤
        ‖localProduct (B.erase s) w‖ * (E * ‖g w‖) :=
      mul_le_mul hp hg'.2 (norm_nonneg _) (norm_nonneg _)
    exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hk
      (by norm_num : (0 : ℝ) ≤ 4)) hd.le).trans_eq (by unfold localProduct; ring)

private lemma zeta_lift {s : ℂ} (h₀ : s ≠ 0) (h₁ : s ≠ 1) :
    ‖riemannZeta s‖ = ‖s‖ ^ 2 / ‖s - 1‖ * ‖zetaScale s‖ := by
  have hp := norm_pos_iff.mpr h₀
  have hq := norm_pos_iff.mpr (sub_ne_zero.mpr h₁)
  rw [scale_eq h₁, norm_div, norm_mul, norm_pow]
  field_simp

private lemma zeta_lift_deriv {s : ℂ} (h₀ : s ≠ 0) (h₁ : s ≠ 1) (h : riemannZeta s = 0) :
    ‖deriv riemannZeta s‖ = ‖s‖ ^ 2 / ‖s - 1‖ * ‖deriv zetaScale s‖ := by
  have hp := norm_pos_iff.mpr h₀
  have hq := norm_pos_iff.mpr (sub_ne_zero.mpr h₁)
  rw [zeta_scale_at_zero h₀ h₁ h, norm_mul, norm_div, norm_pow]
  field_simp

private lemma lift_right {s : ℂ} (hs : s.re = 1 / 2) {d : ℝ} (hd : 0 < d)
    (hd' : d ≤ 1 / 16) :
    ‖s‖ ^ 2 / ‖s - 1‖ ≤ ‖s + d‖ ^ 2 / ‖s + d - 1‖ := by
  have hh : ‖s‖ ^ 2 ≤ ‖s + d‖ ^ 2 := by
    have h := horizontal_sq s 0 d
    rw [sub_zero, sub_zero, Complex.zero_re, hs] at h
    nlinarith
  have hu : ‖s + d - 1‖ ≤ ‖s - 1‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [horizontal_sq, hs, Complex.one_re]
    nlinarith
  have hp := Complex.re_le_norm (1 - (s + d))
  rw [Complex.sub_re, Complex.one_re, Complex.add_re, Complex.ofReal_re, hs, norm_sub_rev] at hp
  exact div_le_div₀ (sq_nonneg _) hh (by linarith) hu

private lemma lift_left {s : ℂ} (hs : s.re = 1 / 4) {d : ℝ} (hd : 0 < d)
    (hd' : d ≤ 1 / 16) :
    ‖s + d‖ ^ 2 / ‖s + d - 1‖ ≤ Real.exp (10 * d) * (‖s‖ ^ 2 / ‖s - 1‖) := by
  have h₀ : 1 / 4 ≤ ‖s‖ := hs.ge.trans (Complex.re_le_norm _)
  have h₁ : 1 / 2 ≤ ‖s + d - 1‖ := by
    have h := Complex.re_le_norm (1 - (s + d))
    rw [Complex.sub_re, Complex.one_re, Complex.add_re, Complex.ofReal_re, hs, norm_sub_rev] at h
    linarith
  have h₂ : ‖s + d‖ ≤ ‖s‖ * Real.exp (4 * d) := by
    refine (norm_add_le _ _).trans ?_
    rw [Complex.norm_of_nonneg hd.le]
    nlinarith [Real.add_one_le_exp (4 * d)]
  have h₃ : ‖s - 1‖ ≤ ‖s + d - 1‖ * Real.exp (2 * d) := by
    have h := norm_sub_le (s + d - 1) (d : ℂ)
    rw [show s + d - 1 - d = s - 1 by ring, Complex.norm_of_nonneg hd.le] at h
    nlinarith [Real.add_one_le_exp (2 * d)]
  have h₄ : 0 < ‖s - 1‖ := by
    have h := Complex.re_le_norm (1 - s)
    rw [Complex.sub_re, Complex.one_re, hs, norm_sub_rev] at h
    linarith
  rw [← mul_div_assoc, div_le_div_iff₀ (by linarith : 0 < ‖s + d - 1‖) h₄]
  refine (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) h₂ 2) h₃
    (norm_nonneg _) (sq_nonneg _)).trans_eq ?_
  rw [mul_pow, sq (Real.exp _), ← Real.exp_add, show 10 * d = (4 * d + 4 * d) + 2 * d by ring,
    Real.exp_add (4 * d + 4 * d)]
  ring

end Comparison

end SquarefreeMean

namespace SquarefreeMean
section Shift

open Set Metric Bornology Asymptotics

private def shiftConstant (C : ℝ) : ℝ := 2 * 928 * logConstant C + 10 / Real.log 2

private lemma scale_shift_left (rh : RiemannHypothesis) (hsimp : SimpleZeros) {C H : ℝ} (hC : 0 < C)
    (hl : ∀ z : ℂ, z.re = 2 → 1 ≤ C * ‖riemannZeta z‖)
    {s : ℂ} (hs : s.re = 1 / 4) (hH : 2 + |s.im| ≤ H)
    {d : ℝ} (hd : 0 < d) (hd' : d ≤ 1 / 16) :
    ‖riemannZeta (s + d)‖ ≤ Real.exp (shiftConstant C * Real.log H * d) * ‖riemannZeta s‖ := by
  have he := (shift_variation rh hsimp hC hl (Or.inl hs) hH hd hd').1 hs
  have h₂ : 2 ≤ H := by linarith [abs_nonneg s.im]
  have hh := Real.log_le_log (by norm_num : (0 : ℝ) < 2) h₂
  have hp := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hq : 0 ≤ logConstant C * Real.log H :=
    mul_nonneg (logConstant_pos _).le (hp.le.trans hh)
  have hr : 10 + 928 * (logConstant C * Real.log H) ≤ shiftConstant C * Real.log H := by
    have hn := mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 10 / Real.log 2)
    rw [div_mul_cancel₀ _ hp.ne'] at hn
    unfold shiftConstant
    linarith
  have h₀ : s ≠ 0 := fun e ↦ by norm_num [e] at hs
  have h₁ : s ≠ 1 := fun e ↦ by norm_num [e] at hs
  have h₀' : s + d ≠ 0 := fun e ↦ by
    have hh' := congrArg Complex.re e
    rw [Complex.add_re, Complex.ofReal_re, Complex.zero_re] at hh'
    linarith
  have h₁' : s + d ≠ 1 := fun e ↦ by
    have hh' := congrArg Complex.re e
    rw [Complex.add_re, Complex.ofReal_re, Complex.one_re] at hh'
    linarith
  rw [zeta_lift h₀ h₁, zeta_lift h₀' h₁']
  refine (mul_le_mul (lift_left hs hd hd') he (norm_nonneg _) (by positivity)).trans ?_
  rw [mul_mul_mul_comm, ← Real.exp_add, ← add_mul]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hr hd.le))
    (by positivity)

private lemma scale_shift_right (rh : RiemannHypothesis) (hsimp : SimpleZeros) {C H : ℝ} (hC : 0 < C)
    (hl : ∀ z : ℂ, z.re = 2 → 1 ≤ C * ‖riemannZeta z‖)
    {s : ℂ} (hs : s.re = 1 / 2) (hz : riemannZeta s = 0) (hH : 2 + |s.im| ≤ H)
    {d : ℝ} (hd : 0 < d) (hd' : 2 * d ≤ 1 / 16) :
    2 * d * ‖deriv riemannZeta s‖ ≤
      Real.exp (shiftConstant C * Real.log H * d) * ‖riemannZeta (s + ↑(2 * d))‖ := by
  have he := (shift_variation rh hsimp hC hl (Or.inr hs) hH (by positivity) hd').2 hz
  have hp := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hh := Real.log_pos (by linarith [abs_nonneg s.im] : 1 < H)
  have hr : 928 * (logConstant C * Real.log H) * (2 * d) ≤ shiftConstant C * Real.log H * d := by
    unfold shiftConstant
    linarith [show 0 ≤ 10 / Real.log 2 * Real.log H * d by positivity]
  have h₀ : s ≠ 0 := fun e ↦ by norm_num [e] at hs
  have h₁ : s ≠ 1 := fun e ↦ by norm_num [e] at hs
  have h₀' : s + ↑(2 * d) ≠ 0 := fun e ↦ by
    have hh' := congrArg Complex.re e
    rw [Complex.add_re, Complex.ofReal_re, Complex.zero_re] at hh'
    linarith
  have h₁' : s + ↑(2 * d) ≠ 1 := fun e ↦ by
    have hh' := congrArg Complex.re e
    rw [Complex.add_re, Complex.ofReal_re, Complex.one_re] at hh'
    linarith
  rw [zeta_lift_deriv h₀ h₁ hz, zeta_lift h₀' h₁', mul_left_comm (2 * d)]
  refine (mul_le_mul (lift_right hs (by positivity) hd') he (by positivity)
    (by positivity)).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hr) (by positivity)

/-- Horizontal shift estimates for both zeta factors, including the simple zero
in the denominator. The proof uses finite factors and a logarithm in a disk. -/
theorem shift_bounds (rh : RiemannHypothesis) (hsimp : SimpleZeros) : ShiftBounds :=
  center_lower.elim fun C ⟨hC,hl⟩ ↦
    have hp := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    have hq := logConstant_pos C
    ⟨shiftConstant C, by unfold shiftConstant; positivity, by
      filter_upwards [eventually_ge_atTop (32 : ℝ)] with T hT ρ
      have ht : 0 < T := by linarith
      have hd := inv_pos.mpr ht
      have hh : T⁻¹ ≤ 1 / 32 := by
        simpa only [one_div] using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 32) hT
      have hz : (ρ.val / 2).re = 1 / 4 := by
        rw [Complex.div_ofNat_re, critical rh]
        norm_num
      have hγ : 2 + |(ρ.val / 2).im| ≤ 2 + |ρ.val.im| := by
        rw [Complex.div_ofNat_im, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith [abs_nonneg ρ.val.im]
      have h₁ := scale_shift_left rh hsimp hC hl hz hγ hd (by linarith)
      have h₂ := scale_shift_right rh hsimp hC hl (critical rh ρ) ρ.property.1 le_rfl hd (by linarith)
      rw [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_inv] at h₂
      rw [Complex.ofReal_inv] at h₁
      rw [samplePoint, ratioCost, div_eq_mul_inv _ T, div_eq_mul_inv _ T,
        mul_add, mul_div_cancel₀ _ (two_ne_zero (α := ℂ))]
      exact ⟨h₁,h₂⟩⟩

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
        Conditions ∧ Tendsto logMean atTop (𝓝 (∑' ρ, ‖coefficient ρ‖ ^ 2))) :=
  criterion_from_reflection fun hc ↦ ⟨shift_bounds hc.1 hc.2.1, ha hc⟩

end Shift

end SquarefreeMean

namespace SquarefreeMean
section FourierAux

open Set Metric Bornology Asymptotics


open scoped FourierTransform

private lemma inverse_square {f F : ℝ → ℂ} (hf : Integrable f) (hF : Integrable F)
    (hc : Continuous F) (he : 𝓕⁻ F = f) :
    Integrable (fun t ↦ ‖f t‖ ^ 2) ∧ Integrable (fun y ↦ ‖F y‖ ^ 2) ∧
    (∫ t, ‖f t‖ ^ 2) = ∫ y, ‖F y‖ ^ 2 := by
  have hi : Integrable (𝓕 F) := by
    have h : Integrable (𝓕⁻ F) := he.symm ▸ hf
    simpa only [Real.fourierInv_eq_fourier_neg, neg_neg, Function.comp_def] using! h.comp_neg
  have hu : 𝓕 f = F := by rw [← he, hc.fourier_fourierInv_eq hF hi]
  have hp := VectorFourier.integral_sesq_fourierIntegral_eq_neg_flip (L := innerₗ ℝ)
    (innerSL ℂ (E := ℂ)) Real.continuous_fourierChar continuous_inner hf hF
  have hi : (innerₗ ℝ).flip = innerₗ ℝ := by ext; rfl
  rw [hi] at hp
  change (∫ y, inner ℂ (𝓕 f y) (F y)) = ∫ t, inner ℂ (f t) (𝓕⁻ F t) at hp
  simp only [hu, he, RCLike.inner_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    integral_complex_ofReal, Complex.ofReal_inj] at hp
  have hB (y : ℝ) : ‖F y‖ ≤ ∫ t, ‖f t‖ := by
    rw [← hu]
    exact Real.norm_fourier_le_integral_norm _ _
  refine ⟨?_, ?_, hp.symm⟩
  case refine_2 =>
    simpa only [sq] using hF.norm.mul_bdd hF.norm.aestronglyMeasurable
      (Eventually.of_forall fun y ↦ (norm_norm _).le.trans (hB y))
  have hb (t : ℝ) : ‖f t‖ ≤ ∫ y, ‖F y‖ := by
    rw [← he, Real.fourierInv_eq_fourier_neg]
    exact Real.norm_fourier_le_integral_norm _ _
  simpa only [sq] using hf.norm.mul_bdd hf.norm.aestronglyMeasurable
    (Eventually.of_forall fun t ↦ (norm_norm _).le.trans (hb t))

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

private lemma spectral_re (z : ℂ) : (spectralPoint z).re = 1 / 4 + 2 * Real.pi * z.re := by
  simp [spectralPoint]

private lemma scale_nz (rh : RiemannHypothesis) {s : ℂ} (h : 1 / 2 < s.re) : zetaScale s ≠ 0 := by
  by_cases hs : s = 1
  · exact hs.symm ▸ zeta_scale_one
  · have hz : riemannZeta s ≠ 0 :=
      fun e ↦ h.ne' (rh s e (pos_nontrivial (by linarith)) hs)
    have hn : s ≠ 0 := fun e ↦ by norm_num [e] at h
    rw [scale_eq hs]
    exact div_ne_zero (mul_ne_zero (sub_ne_zero.mpr hs) hz) (pow_ne_zero _ hn)

private lemma analyticSquare_diff_of {s : ℂ} (hs : 0 < s.re) (hn : zetaScale (2 * s) ≠ 0) :
    DifferentiableAt ℂ analyticSquare s :=
  have hop : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hd : DifferentiableOn ℂ regularNum {z : ℂ | 0 < z.re} :=
    fun z hz ↦ (regular_diff_pair _ hz).2.differentiableWithinAt
  have hp := (Complex.differentiableOn_dslope
    (c := 1) (hop.mem_nhds (by change 0 < (1 : ℂ).re; simp))).mpr hd
  have hh : 0 < (2 * s).re := by simp; linarith
  have hf := zeta_scale_bound.1 (2 * s) (by linarith)
  ((hp.differentiableAt (hop.mem_nhds (by change 0 < s.re; linarith))).mul
    differentiableAt_id).div ((hf.comp s (differentiableAt_id.const_mul 2)).const_mul 4)
      (mul_ne_zero (by norm_num) hn)

private lemma analyticSquare_diff (rh : RiemannHypothesis) {s : ℂ} (hs : 1 / 4 < s.re) :
    DifferentiableAt ℂ analyticSquare s :=
  analyticSquare_diff_of (by linarith) (scale_nz rh (by simp; linarith))

private lemma regularNum_one : regularNum 1 = 0 := by
  have hn : riemannZeta 2 ≠ 0 := riemannZeta_ne_zero_of_one_le_re (by norm_num)
  have h₁ : zetaScale 1 = 1 := by
    rw [zetaScale, regular_continuation (by simp : 0 < (1 : ℂ).re)]
    simp [regular]
  rw [regularNum, h₁, mul_one, mul_one, scale_eq (by norm_num : (2 : ℂ) ≠ 1)]
  field_simp
  ring

private lemma analyticSquare_eq {s : ℂ} (h0 : s ≠ 0) (h1 : s ≠ 1)
    (h2 : 2 * s ≠ 1) (hn : riemannZeta (2 * s) ≠ 0) :
    analyticSquare s = corrected s := by
  have hu : zetaScale (2 * s) ≠ 0 := by
    rw [scale_eq h2]
    exact div_ne_zero (mul_ne_zero (sub_ne_zero.mpr h2) hn)
      (pow_ne_zero _ (mul_ne_zero two_ne_zero h0))
  rw [analyticSquare, dslope_of_ne _ h1, slope_def_field, regularNum_one,
    sub_zero, regular_quotient h0 h1 h2 hn, regularDen]
  have hv := sub_ne_zero.mpr h1
  rw [div_eq_iff (mul_ne_zero (by norm_num : (4 : ℂ) ≠ 0) hu)]
  field_simp

private lemma analyticSquare_right {s : ℂ} (hs : 1 < s.re) : analyticSquare s = corrected s := by
  have h0 : s ≠ 0 := fun e ↦ by norm_num [e] at hs
  have h1 : s ≠ 1 := fun e ↦ by norm_num [e] at hs
  have h2 : 2 * s ≠ 1 := fun e ↦ by
    have hh := congrArg Complex.re e
    simp at hh
    linarith
  exact analyticSquare_eq h0 h1 h2 (riemannZeta_ne_zero_of_one_le_re (by simp; linarith))

private lemma spectrum_diff (rh : RiemannHypothesis) {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hm : ∀ᵐ v ∂μ, v ∈ Icc (0 : ℝ) 1) {T : ℝ} (ht : 0 ≤ T)
    {z : ℂ} (hz : 0 < z.re) : DifferentiableAt ℂ (spectrum μ T) z :=
  have hs : 1 / 4 < (spectralPoint z).re := by
    rw [spectral_re]
    exact lt_add_of_pos_right _ (by positivity)
  have hd : DifferentiableAt ℂ spectralPoint z := by unfold spectralPoint; fun_prop
  ((analyticSquare_diff rh hs).mul (multiplier_diff hm ht _)).comp z hd

end FourierAux

end SquarefreeMean

namespace SquarefreeMean
section Strip

open Set Metric Bornology Asymptotics


open scoped FourierTransform

/-- Absolute convergence at two endpoints, with vanishing along selected
horizontal edges. There is no uniformity in the auxiliary parameters here. -/
def StripDecay (F : ℂ → ℂ) (a b : ℝ) : Prop :=
  Integrable (vertical F a) ∧ Integrable (vertical F b) ∧
    ∃ y B : ℕ → ℝ, Tendsto y atTop atTop ∧ Tendsto B atTop (𝓝 0) ∧
      ∀ n, ∀ x ∈ Icc a b,
        ‖F (x + ↑(y n) * Complex.I)‖ ≤ B n ∧ ‖F (x + ↑(-y n) * Complex.I)‖ ≤ B n

variable {F : ℂ → ℂ} {a b : ℝ}

private lemma edges_vanish {y B : ℕ → ℝ} (hab : a ≤ b) (ht : Tendsto B atTop (𝓝 0))
    (h : ∀ n, ∀ x ∈ Icc a b, ‖F (x + ↑(y n) * Complex.I)‖ ≤ B n) :
    Tendsto (fun n ↦ ∫ x in a..b, F (x + ↑(y n) * Complex.I)) atTop (𝓝 0) := by
  refine tendsto_zero_iff_norm_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ norm_nonneg _) ?_
    (show Tendsto (fun n ↦ B n * |b - a|) atTop (𝓝 0) by simpa using ht.mul_const |b - a|)
  intro n
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  rw [Set.uIoc_of_le hab]
  exact fun x hx ↦ h n x (Ioc_subset_Icc_self hx)

/-- A rectangle shift on a vertical strip without poles. -/
theorem integral_vertical_shift (hab : a ≤ b) (hs : StripDecay F a b)
    (hd : ∀ z : ℂ, z.re ∈ Icc a b → DifferentiableAt ℂ F z) :
    (∫ y, vertical F a y) = ∫ y, vertical F b y := by
  obtain ⟨ha,hb,y,B,hy,hB,he⟩ := hs
  have hlo := edges_vanish (F := F) (y := fun n ↦ -y n) hab hB fun n x hx ↦ (he n x hx).2
  have hup := edges_vanish (F := F) (y := y) hab hB fun n x hx ↦ (he n x hx).1
  have hm : Tendsto (fun n ↦ -y n) atTop atBot := tendsto_neg_atTop_atBot.comp hy
  have hi := intervalIntegral_tendsto_integral ha hm hy
  have hj := intervalIntegral_tendsto_integral hb hm hy
  have hk := (((hlo.sub hup).add (hj.const_mul Complex.I)).sub (hi.const_mul Complex.I))
  have hv (n : ℕ) := Complex.integral_boundary_rect_eq_zero_of_differentiableOn F
    ⟨a,-y n⟩ ⟨b,y n⟩ fun z hz ↦ (hd z (by
      simpa only [Set.uIcc_of_le hab] using (Complex.mem_reProdIm.mp hz).1)).differentiableWithinAt
  have hu := tendsto_nhds_unique hk (tendsto_const_nhds (x := (0 : ℂ)) |>.congr
    fun n ↦ by simpa only [smul_eq_mul, vertical] using (hv n).symm)
  rw [sub_zero, zero_add, ← mul_sub, mul_eq_zero] at hu
  exact (sub_eq_zero.mp (hu.resolve_left Complex.I_ne_zero)).symm

private def shiftIntegrand (F : ℂ → ℂ) (t : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (↑(2 * Real.pi * t) * z) * F z

private lemma shift_norm (F : ℂ → ℂ) (t x y : ℝ) :
    ‖shiftIntegrand F t (x + y * Complex.I)‖ =
      Real.exp (2 * Real.pi * t * x) * ‖F (x + y * Complex.I)‖ := by
  rw [shiftIntegrand, norm_mul, Complex.norm_exp]
  simp

private lemma shift_integrable (t : ℝ) (h : Integrable (vertical F a)) :
    Integrable (vertical (shiftIntegrand F t) a) :=
  h.bdd_mul (c := Real.exp (2 * Real.pi * t * a))
    (f := fun y : ℝ ↦ Complex.exp (↑(2 * Real.pi * t) * (↑a + ↑y * Complex.I)))
    (by exact (show Continuous (fun y : ℝ ↦
      Complex.exp (↑(2 * Real.pi * t) * (↑a + ↑y * Complex.I))) by fun_prop).aestronglyMeasurable)
    (Eventually.of_forall fun y ↦ by rw [Complex.norm_exp]; simp)

private lemma shift_decay (t : ℝ) (ha : 0 < a) (hs : StripDecay F a b) :
    StripDecay (shiftIntegrand F t) a b := by
  obtain ⟨h₁,h₂,y,B,hy,hB,he⟩ := hs
  let C := Real.exp (|2 * Real.pi * t| * b)
  refine ⟨shift_integrable t h₁,shift_integrable t h₂,y,fun n ↦ C * B n,hy,
    by simpa using hB.const_mul C, fun n x hx ↦ ?_⟩
  have h : Real.exp (2 * Real.pi * t * x) ≤ C :=
    Real.exp_le_exp.mpr (mul_le_mul (le_abs_self _) hx.2 (ha.le.trans hx.1) (abs_nonneg _))
  rw [shift_norm, shift_norm]
  exact ⟨mul_le_mul h (he n x hx).1 (norm_nonneg _) (Real.exp_pos _).le,
    mul_le_mul h (he n x hx).2 (norm_nonneg _) (Real.exp_pos _).le⟩

private lemma shift_inverse (F : ℂ → ℂ) (a t : ℝ) :
    (∫ y, vertical (shiftIntegrand F t) a y) =
      ↑(Real.exp (2 * Real.pi * a * t)) * 𝓕⁻ (vertical F a) t := by
  rw [Real.fourierInv_eq', ← integral_const_mul]
  apply integral_congr_ae
  refine Eventually.of_forall fun y ↦ ?_
  dsimp only
  rw [Real.inner_apply, smul_eq_mul, ← mul_assoc, Complex.ofReal_exp, ← Complex.exp_add]
  unfold vertical shiftIntegrand
  congr 2
  push_cast
  ring

private lemma shift_weighted {f : ℝ → ℂ} (ha : 0 < a) (hab : a ≤ b) (hs : StripDecay F a b)
    (hd : ∀ z : ℂ, 0 < z.re → DifferentiableAt ℂ F z)
    (he : 𝓕⁻ (vertical F b) = fun t ↦ f t * ↑(Real.exp (-(2 * Real.pi * b) * t))) :
    𝓕⁻ (vertical F a) = fun t ↦ f t * ↑(Real.exp (-(2 * Real.pi * a) * t)) := by
  ext t
  have hu := integral_vertical_shift hab (shift_decay t ha hs) fun z hz ↦
    (show DifferentiableAt ℂ (fun w ↦ Complex.exp (↑(2 * Real.pi * t) * w)) z by
      fun_prop).mul (hd z (ha.trans_le hz.1))
  rw [shift_inverse, shift_inverse, he] at hu
  simp only [neg_mul, Real.exp_neg, Complex.ofReal_inv] at hu ⊢
  have hp : (↑(Real.exp (2 * Real.pi * a * t)) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  have hq : (↑(Real.exp (2 * Real.pi * b * t)) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  rw [mul_left_comm _ (f t), mul_inv_cancel₀ hq, mul_one] at hu
  rw [← hu, mul_right_comm, mul_inv_cancel₀ hp, one_mul]

end Strip

end SquarefreeMean

namespace SquarefreeMean
section Inversion

open Set Metric Bornology Asymptotics


open scoped FourierTransform

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {T a b : ℝ}

private lemma causal_continuous {x : ℝ} (hx : x ≠ 0)
    (hc : ContinuousAt (fun u ↦ count (Real.exp u)) x) : ContinuousAt causal x := by
  rcases lt_or_gt_of_ne hx with h | h
  · exact (continuousAt_const (y := (0 : ℂ))).congr
      ((gt_mem_nhds h).mono fun y hy ↦
        (indicator_of_notMem (not_lt.mpr (le_of_lt hy)) signal).symm)
  · have ht : ContinuousAt signal x := Complex.continuous_ofReal.continuousAt.comp
      ((show ContinuousAt (fun t : ℝ ↦ Real.exp (-t / 4)) x by fun_prop).mul
        (hc.sub (continuousAt_const.mul Real.continuous_exp.continuousAt)))
    exact ht.congr ((lt_mem_nhds h).mono fun _ hy ↦ (indicator_of_mem hy signal).symm)

private lemma bilateral_continuous [NullSingletonClass μ] (hm : ∀ᵐ v ∂μ, v ∈ Icc (0 : ℝ) 1) (T : ℝ) :
    Continuous (bilateral μ T) := by
  refine continuous_iff_continuousAt.mpr fun t ↦ ?_
  let g (v : ℝ) := t + v * Real.exp (-T)
  have hi : Function.Injective g := fun _ _ h ↦
    mul_right_cancel₀ (Real.exp_pos (-T)).ne' (add_left_cancel h)
  have hn := ((count_mono.comp Real.exp_monotone).countable_not_continuousAt.preimage hi).ae_notMem μ
  have hz := ((countable_singleton (0 : ℝ)).preimage hi).ae_notMem μ
  let B := mainBound * Real.exp (3 * ((t + 1) + Real.exp (-T)) / 4)
  refine continuousAt_of_dominated
    (F := fun x v ↦ causal (x + v * Real.exp (-T)))
    (Eventually.of_forall fun x ↦ (causal_meas.comp (by fun_prop)).aestronglyMeasurable)
    ?_ (integrable_const B) ?_
  · filter_upwards [gt_mem_nhds (lt_add_one t)] with x hx
    exact hm.mono fun v hv ↦ by
      unfold causal
      rw [Set.indicator]
      split_ifs
      · exact smooth_point_bound (le_of_lt hx) hv
      · rw [norm_zero]
        exact mul_nonneg mainBound_pos.le (Real.exp_pos _).le
  · filter_upwards [hz,hn] with v hv hu
    have hp : g v ≠ 0 := hv
    have hq : ContinuousAt (fun u ↦ count (Real.exp u)) (g v) := not_not.mp hu
    exact (causal_continuous hp hq).comp (f := fun x ↦ x + v * Real.exp (-T))
      (by fun_prop)

private lemma weighted_continuous [NullSingletonClass μ] (hm : ∀ᵐ v ∂μ, v ∈ Icc (0 : ℝ) 1) (T a : ℝ) :
    Continuous (weightedSignal μ T a) :=
  (bilateral_continuous hm T).mul (by fun_prop)

private lemma fourier_integrand (μ : Measure ℝ) (T a y t : ℝ) :
    Complex.exp (↑(-2 * Real.pi * inner ℝ t y) * Complex.I) • weightedSignal μ T a t =
      bilateral μ T t * twist (spectralPoint (a + y * Complex.I)) t := by
  rw [smul_eq_mul, Real.inner_apply, weightedSignal, mul_left_comm, Complex.ofReal_exp,
    ← Complex.exp_add, twist]
  unfold spectralPoint
  congr 2
  push_cast
  ring

private lemma right_fourier (hm : ∀ᵐ v ∂μ, v ∈ Icc (0 : ℝ) 1) (ht : 0 ≤ T)
    (hb : 1 < 1 / 4 + 2 * Real.pi * b) :
    Integrable (weightedSignal μ T b) ∧ 𝓕 (weightedSignal μ T b) = vertical (spectrum μ T) b := by
  have hh (y : ℝ) : 1 < (spectralPoint (b + y * Complex.I)).re := by
    simpa only [spectral_re, Complex.add_re, Complex.ofReal_re, Complex.mul_I_re,
      Complex.ofReal_im, neg_zero, add_zero] using hb
  constructor
  · have hu := (whole_laplace_pair hm ht (hh 0)).1
    simp only [← fourier_integrand] at hu
    simpa only [Real.inner_apply, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
      one_smul] using hu
  · funext y
    rw [Real.fourier_eq', vertical, spectrum, analyticSquare_right (hh y)]
    simp only [fourier_integrand, (whole_laplace_pair hm ht (hh y)).2]

/-- Inversion after moving the contour from a line of absolute convergence.
The hypothesis consists only of vertical integrability and decaying edge bounds. -/
theorem inverse_on_strip (rh : RiemannHypothesis) [NullSingletonClass μ]
    (hm : ∀ᵐ v ∂μ, v ∈ Icc (0 : ℝ) 1) (ht : 0 ≤ T)
    (ha : 0 < a) (hab : a ≤ b) (hb : 1 < 1 / 4 + 2 * Real.pi * b)
    (hs : StripDecay (spectrum μ T) a b) :
    𝓕⁻ (vertical (spectrum μ T) a) = weightedSignal μ T a :=
  have h := right_fourier hm ht hb
  have hi := (weighted_continuous hm T b).fourierInv_fourier_eq h.1 (h.2.symm ▸ hs.2.1)
  shift_weighted (f := bilateral μ T) ha hab hs (fun _ ↦ spectrum_diff rh hm ht)
    (by rw [← h.2, hi]; rfl)

end Inversion

end SquarefreeMean

namespace SquarefreeMean
section Energy

open Set Metric Bornology Asymptotics


open scoped FourierTransform

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {T a b : ℝ}

omit [IsProbabilityMeasure μ] in
private lemma weight_zero (hm : ∀ᵐ v ∂μ, v ∈ Icc (0 : ℝ) 1)
    (ht : 0 ≤ T) {t : ℝ} (hn : t ≤ -1) : weightedSignal μ T a t = 0 := by
  rw [weightedSignal, bilateral_zero hm ht hn, zero_mul]

private lemma weight_integrable [NullSingletonClass μ] (hm : ∀ᵐ v ∂μ, v ∈ Icc (0 : ℝ) 1)
    (ht : 0 ≤ T) (ha : 0 < a)
    (he : 𝓕⁻ (vertical (spectrum μ T) (a / 2)) = weightedSignal μ T (a / 2)) :
    Integrable (weightedSignal μ T a) := by
  let F := vertical (spectrum μ T) (a / 2)
  have hc := weighted_continuous hm T a
  have hi : (Ioi (-1 : ℝ)).indicator (weightedSignal μ T a) = weightedSignal μ T a :=
    indicator_eq_self.mpr fun t h ↦ by
      by_contra hn
      exact h (weight_zero hm ht (le_of_not_gt hn))
  rw [← hi, integrable_indicator_iff measurableSet_Ioi,
    ← Ioc_union_Ioi_eq_Ioi (show (-1 : ℝ) ≤ 0 by norm_num), integrableOn_union]
  refine ⟨hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self, ?_⟩
  have hi' := (integrableOn_exp_mul_Ioi (a := -(2 * Real.pi * (a / 2)))
    (by exact neg_lt_zero.mpr (by positivity)) 0).const_mul (∫ y, ‖F y‖)
  apply hi'.mono' hc.aestronglyMeasurable
  refine Eventually.of_forall fun t ↦ ?_
  have hu : ‖weightedSignal μ T (a / 2) t‖ ≤ ∫ y, ‖F y‖ := by
    rw [← he, Real.fourierInv_eq_fourier_neg]
    exact Real.norm_fourier_le_integral_norm _ _
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hu
    (Real.exp_pos (-(2 * Real.pi * (a / 2)) * t)).le)
  simp only [weightedSignal, norm_mul, Complex.norm_of_nonneg (Real.exp_pos _).le,
    mul_assoc, ← Real.exp_add]
  ring_nf

/-- A direct Plancherel equality in rescaled coordinates. Inversion on a
second line closer to the poles proves integrability on the first line. -/
theorem spectral_energy (rh : RiemannHypothesis) [NullSingletonClass μ]
    (hm : ∀ᵐ v ∂μ, v ∈ Icc (0 : ℝ) 1) (ht : 0 ≤ T)
    (ha : 0 < a) (hab : a ≤ b) (hb : 1 < 1 / 4 + 2 * Real.pi * b)
    (hs : StripDecay (spectrum μ T) a b) (hs' : StripDecay (spectrum μ T) (a / 2) b) :
    Integrable (fun t ↦ ‖weightedSignal μ T a t‖ ^ 2) ∧
    Integrable (fun y ↦ ‖vertical (spectrum μ T) a y‖ ^ 2) ∧
    (∫ t, ‖weightedSignal μ T a t‖ ^ 2) = ∫ y, ‖vertical (spectrum μ T) a y‖ ^ 2 := by
  have hi := inverse_on_strip rh hm ht ha hab hb hs
  have hj := inverse_on_strip rh hm ht (by positivity) (by linarith) hb hs'
  refine inverse_square (weight_integrable hm ht ha hj) hs.1 ?_ hi
  refine continuous_iff_continuousAt.mpr fun y ↦ ?_
  have hp : 0 < ((a : ℂ) + y * Complex.I).re := by simpa using ha
  exact (spectrum_diff rh hm ht hp).continuousAt.comp
    (f := fun y : ℝ ↦ (a : ℂ) + y * Complex.I) (by fun_prop)

/-- The line corresponding to the weight exp(-t/T). -/
def diagonal (T : ℝ) : ℝ := (T⁻¹ / 2) / (2 * Real.pi)

/-- Absolute convergence and horizontal decay used in (5). -/
def PositiveStrips (μ : Measure ℝ) (T : ℝ) : Prop :=
  StripDecay (spectrum μ T) (diagonal T) (1 / (2 * Real.pi)) ∧
  StripDecay (spectrum μ T) (diagonal T / 2) (1 / (2 * Real.pi))

private lemma diagonal_eq (T : ℝ) : 2 * Real.pi * diagonal T = T⁻¹ / 2 := by
  rw [diagonal, mul_div_cancel₀ _ (by positivity : 2 * Real.pi ≠ 0)]

private lemma whole_energy (rh : RiemannHypothesis) [NullSingletonClass μ]
    (hm : ∀ᵐ v ∂μ, v ∈ Icc (0 : ℝ) 1) (ht : 1 ≤ T) (hs : PositiveStrips μ T) :
    Integrable (fun t ↦ ‖weightedSignal μ T (diagonal T) t‖ ^ 2) ∧
    Integrable (fun y ↦ ‖vertical (spectrum μ T) (diagonal T) y‖ ^ 2) ∧
    (∫ t, ‖weightedSignal μ T (diagonal T) t‖ ^ 2) =
      ∫ y, ‖vertical (spectrum μ T) (diagonal T) y‖ ^ 2 := by
  have hp := zero_lt_one.trans_le ht
  refine spectral_energy rh hm hp.le ?_ ?_ ?_ hs.1 hs.2
  · unfold diagonal
    positivity
  · exact div_le_div_of_nonneg_right (by linarith [inv_le_one_of_one_le₀ ht]) (by positivity)
  · rw [mul_div_cancel₀ _ (by positivity : 2 * Real.pi ≠ 0)]
    norm_num

omit [IsProbabilityMeasure μ] in
private lemma weight_eq (hm : ∀ᵐ v ∂μ, v ∈ Icc (0 : ℝ) 1)
    (ht : 0 ≤ T) {t : ℝ} (hp : 0 < t) :
    weightedSignal μ T (diagonal T) t = damp (forwardSmooth μ T) T t := by
  rw [weightedSignal, diagonal_eq, bilateral_pos hm ht hp, damp]
  ring_nf

private lemma negative_energy (hm : ∀ᵐ v ∂μ, v ∈ Icc (0 : ℝ) 1) (ht : 1 ≤ T) :
    |∫ t in Ioc (-1 : ℝ) 0, ‖weightedSignal μ T (diagonal T) t‖ ^ 2| ≤
      (mainBound * Real.exp 1 * Real.exp 1) ^ 2 := by
  have hp := zero_lt_one.trans_le ht
  have hb : ∀ᵐ t ∂volume.restrict (Ioc (-1 : ℝ) 0),
      ‖‖weightedSignal μ T (diagonal T) t‖ ^ 2‖ ≤ (mainBound * Real.exp 1 * Real.exp 1) ^ 2 :=
    ae_restrict_of_forall_mem measurableSet_Ioc fun t h ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ _
      rw [weightedSignal, norm_mul, Complex.norm_of_nonneg (Real.exp_pos _).le, diagonal_eq]
      exact mul_le_mul (negative_bound hm hp.le h.2)
        (Real.exp_le_exp.mpr (by nlinarith [inv_le_one_of_one_le₀ ht, h.1, h.2]))
        (Real.exp_pos _).le (mul_nonneg mainBound_pos.le (Real.exp_pos _).le)
  simpa [Real.norm_eq_abs] using norm_integral_le_of_norm_le_const hb

/-- Equation (5) on the positive half-line, up to an explicit absolute
constant contributed by the short negative interval. -/
theorem positive_energy (rh : RiemannHypothesis) [NullSingletonClass μ]
    (hm : ∀ᵐ v ∂μ, v ∈ Icc (0 : ℝ) 1) (ht : 1 ≤ T) (hs : PositiveStrips μ T) :
    AbelL2 (forwardSmooth μ T) T ∧
      |(∫ t in Ioi 0, weightedSquare (forwardSmooth μ T) T t) -
        (∫ y, ‖vertical (spectrum μ T) (diagonal T) y‖ ^ 2)| ≤
          (mainBound * Real.exp 1 * Real.exp 1) ^ 2 := by
  obtain ⟨hi,_,he⟩ := whole_energy rh hm ht hs
  have hp := zero_le_one.trans ht
  constructor
  · have hd : AEStronglyMeasurable (damp (forwardSmooth μ T) T) (volume.restrict (Ioi (0 : ℝ))) :=
      (smooth_measurable μ T).aestronglyMeasurable.mul (show Continuous (fun t : ℝ ↦
        (↑(Real.exp ((-t / T) / 2)) : ℂ)) by fun_prop).aestronglyMeasurable
    refine (memLp_two_iff_integrable_sq_norm hd).mpr (hi.integrableOn.congr ?_)
    exact ae_restrict_of_forall_mem measurableSet_Ioi fun t h ↦ by simp only [weight_eq hm hp h]
  · rw [← he, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioi (-1 : ℝ))
      (f := fun t ↦ ‖weightedSignal μ T (diagonal T) t‖ ^ 2)
      (fun t h ↦ by rw [weight_zero hm hp (le_of_not_gt h), norm_zero]; norm_num),
      ← Ioc_union_Ioi_eq_Ioi (show (-1 : ℝ) ≤ 0 by norm_num),
      setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hi.integrableOn
        hi.integrableOn, setIntegral_congr_fun (s := Ioi 0) measurableSet_Ioi
        (f := fun t ↦ ‖weightedSignal μ T (diagonal T) t‖ ^ 2)
        (g := weightedSquare (forwardSmooth μ T) T)
        (fun t h ↦ by simp only [weight_eq hm hp h, damp_sq]), add_comm, ← sub_sub, sub_self,
      zero_sub, abs_neg]
    exact negative_energy hm ht

end Energy

end SquarefreeMean

namespace SquarefreeMean
section Spectral

open Set Metric Bornology Asymptotics


open scoped FourierTransform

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
  obtain ⟨C,hC⟩ := hr
  refine ⟨(mainBound * Real.exp 1 * Real.exp 1) ^ 2 + C, ?_⟩
  filter_upwards [hs,hC,eventually_ge_atTop 1] with T hp he ht
  obtain ⟨hi,hu⟩ := positive_energy rh hm ht hp
  exact ⟨hi,(abs_sub_le _ _ _).trans (add_le_add hu he)⟩

/-- A purely transform-side sufficient input. -/
def SpectralInput : Prop :=
  ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ NullSingletonClass μ ∧
    (∀ᵐ v ∂μ, v ∈ Icc (0 : ℝ) 1) ∧ MultiplierDecay μ ∧
    (∀ᶠ T in atTop, PositiveStrips μ T) ∧ SpectralReflection μ

private lemma spectral_contour (rh : RiemannHypothesis) (h : SpectralInput) : ContourInput :=
  h.elim fun μ ⟨hp,ha,hm,hd,hs,hr⟩ ↦
    letI := hp
    letI := ha
    ⟨μ,hp,hm,hd,reflection_from_spectrum rh hm hs hr⟩

/-- The criterion using only transform-side hypotheses in the finite direction. -/
theorem criterion_from_spectrum (ha : Conditions → SpectralInput) :
    (Conditions → Tendsto logMean atTop (𝓝 (∑' ρ, ‖coefficient ρ‖ ^ 2))) ∧
    (¬ Conditions → Tendsto logMean atTop atTop) ∧
    (∀ X : ℕ → ℝ, Tendsto X atTop atTop → ∀ C : ℝ,
      (∃ᶠ j in atTop, logMean (X j) ≤ C) →
        Conditions ∧ Tendsto logMean atTop (𝓝 (∑' ρ, ‖coefficient ρ‖ ^ 2))) :=
  criterion_from_contour fun hc ↦ spectral_contour hc.1 (ha hc)

end Spectral

end SquarefreeMean

namespace SquarefreeMean
section Rect

open Set Metric Bornology Asymptotics


/-- Positive orientation with the usual complex line element. -/
def boundaryIntegral (F : ℂ → ℂ) (a b l u : ℝ) : ℂ :=
  ((∫ x in a..b, F (x + l * Complex.I)) - (∫ x in a..b, F (x + u * Complex.I))) +
    Complex.I * (∫ y in l..u, vertical F b y) - Complex.I * (∫ y in l..u, vertical F a y)

variable {a b l u : ℝ} {p : ℂ}

private lemma line_log {g : ℝ → ℂ} {d : ℂ} (h : ∀ t, HasDerivAt g d t)
    (hs : ∀ t ∈ uIcc a b, g t ∈ Complex.slitPlane) :
    d * (∫ t in a..b, (g t)⁻¹) = Complex.log (g b) - Complex.log (g a) := by
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := Complex.log ∘ g)
  · exact fun t ht ↦ (Complex.hasDerivAt_log (hs t ht)).scomp t (h t)
  · exact ContinuousOn.intervalIntegrable fun t ht ↦
      (continuousAt_const.mul ((h t).continuousAt.inv₀
        (Complex.slitPlane_ne_zero (hs t ht)))).continuousWithinAt

private lemma real_deriv (t : ℝ) : HasDerivAt (fun x : ℝ ↦ (x : ℂ)) 1 t := by
  simpa using! Complex.ofRealCLM.hasDerivAt (x := t)

private lemma line_log_x (a b y : ℝ) (h : y ≠ p.im) :
    (∫ x in a..b, ((x : ℂ) + y * Complex.I - p)⁻¹) =
      Complex.log (b + y * Complex.I - p) - Complex.log (a + y * Complex.I - p) := by
  simpa only [one_mul] using line_log (a := a) (b := b)
    (fun t ↦ ((real_deriv t).add_const (y * Complex.I)).sub_const p)
    (fun t _ ↦ by
      apply Complex.mem_slitPlane_iff.mpr
      right
      simpa using sub_ne_zero.mpr h)

private lemma line_log_y (x l u : ℝ) (h : p.re < x) :
    Complex.I * (∫ y in l..u, ((x : ℂ) + y * Complex.I - p)⁻¹) =
      Complex.log (x + u * Complex.I - p) - Complex.log (x + l * Complex.I - p) := by
  simpa only [one_mul] using line_log (a := l) (b := u)
    (fun t ↦ (((real_deriv t).mul_const Complex.I).const_add (x : ℂ)).sub_const p)
    (fun t _ ↦ by
      apply Complex.mem_slitPlane_iff.mpr
      left
      simpa using sub_pos.mpr h)

private lemma line_log_left (x l u : ℝ) (h : x < p.re) :
    Complex.I * (∫ y in l..u, ((x : ℂ) + y * Complex.I - p)⁻¹) =
      Complex.log (-(x + u * Complex.I - p)) - Complex.log (-(x + l * Complex.I - p)) := by
  simpa only [one_mul, Pi.neg_apply, inv_neg, intervalIntegral.integral_neg, neg_mul_neg] using
    line_log (a := l) (b := u)
    (fun t ↦ ((((real_deriv t).mul_const Complex.I).const_add (x : ℂ)).sub_const p).neg)
    (fun t _ ↦ by
      apply Complex.mem_slitPlane_iff.mpr
      left
      simpa using sub_neg.mpr h)

private lemma log_top {z : ℂ} (h : 0 < z.im) :
    Complex.log (-z) = Complex.log z - Real.pi * Complex.I := by
  simp only [Complex.log, norm_neg, Complex.arg_neg_eq_arg_sub_pi_of_im_pos h,
    Complex.ofReal_sub]
  ring

private lemma log_bottom {z : ℂ} (h : z.im < 0) :
    Complex.log (-z) = Complex.log z + Real.pi * Complex.I := by
  simp only [Complex.log, norm_neg, Complex.arg_neg_eq_arg_add_pi_of_im_neg h,
    Complex.ofReal_add]
  ring

private lemma boundary_inv (hp : p.re ∈ Ioo a b) (hq : p.im ∈ Ioo l u) :
    boundaryIntegral (fun z ↦ (z - p)⁻¹) a b l u = 2 * Real.pi * Complex.I := by
  unfold boundaryIntegral vertical
  rw [line_log_x a b l hq.1.ne, line_log_x a b u hq.2.ne', line_log_y b l u hp.2,
    line_log_left a l u hp.1, log_top (by simpa using sub_pos.mpr hq.2),
    log_bottom (by simpa using sub_neg.mpr hq.1)]
  ring

end Rect

end SquarefreeMean

namespace SquarefreeMean
section Subtract

open Set Metric Bornology Asymptotics


open scoped Classical

private def principalPartRemoved (F : ℂ → ℂ) (p c : ℂ) : ℂ → ℂ :=
  dslope (Function.update (fun z ↦ (z - p) * F z) p c) p

variable {F : ℂ → ℂ} {p q c d z : ℂ}

private lemma remove_principal_eq (F : ℂ → ℂ) (c : ℂ) (h : z ≠ p) :
    principalPartRemoved F p c z = F z - c * (z - p)⁻¹ := by
  rw [principalPartRemoved, dslope_of_ne _ h, slope_def_field, Function.update_of_ne h,
    Function.update_self]
  have hh : z - p ≠ 0 := sub_ne_zero.mpr h
  field_simp

private lemma remove_principal_diff (hd : DifferentiableAt ℂ F z) (c : ℂ) (h : z ≠ p) :
    DifferentiableAt ℂ (principalPartRemoved F p c) z :=
  (hd.sub (((differentiableAt_id.sub_const p).inv (sub_ne_zero.mpr h)).const_mul c)
    ).congr_of_eventuallyEq ((eventually_ne_nhds h).mono fun _ hn ↦ remove_principal_eq F c hn)

private lemma remove_principal_center (hd : ∀ᶠ z in 𝓝[≠] p, DifferentiableAt ℂ F z)
    (hc : Tendsto (fun z ↦ (z - p) * F z) (𝓝[≠] p) (𝓝 c)) :
    DifferentiableAt ℂ (principalPartRemoved F p c) p := by
  let g := Function.update (fun z ↦ (z - p) * F z) p c
  have hg : AnalyticAt ℂ g p := by
    refine Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_
      (continuousAt_update_same.mpr hc)
    filter_upwards [hd,self_mem_nhdsWithin] with z hz (hn : z ≠ p)
    exact ((differentiableAt_id.sub_const p).mul hz).congr_of_eventuallyEq
      ((eventually_ne_nhds hn).mono fun _ hu ↦ Function.update_of_ne hu _ _)
  have hs : {z | AnalyticAt ℂ g z} ∈ 𝓝 p := hg.eventually_analyticAt
  have hf : DifferentiableOn ℂ g {z | AnalyticAt ℂ g z} :=
    fun _ (h : AnalyticAt ℂ g _) ↦ h.differentiableAt.differentiableWithinAt
  exact ((Complex.differentiableOn_dslope hs).mpr hf).differentiableAt hs

private lemma remove_principal_other (h : q ≠ p) (c : ℂ)
    (hd : Tendsto (fun z ↦ (z - q) * F z) (𝓝[≠] q) (𝓝 d)) :
    Tendsto (fun z ↦ (z - q) * principalPartRemoved F p c z) (𝓝[≠] q) (𝓝 d) := by
  have hi : Tendsto (fun z ↦ z) (𝓝[≠] q) (𝓝 q) := nhdsWithin_le_nhds
  have ht := (hi.sub_const q).mul (((hi.sub_const p).inv₀ (sub_ne_zero.mpr h)).const_mul c)
  rw [sub_self, zero_mul] at ht
  have hu := hd.sub ht
  rw [sub_zero] at hu
  refine hu.congr' ?_
  filter_upwards [hi.eventually (eventually_ne_nhds h)] with z hz
  simp only [remove_principal_eq F c hz, mul_sub]

private lemma remove_line (F : ℂ → ℂ) (c : ℂ) {a b : ℝ} (g : ℝ → ℂ) (hg : Continuous g)
    (h : ∀ x ∈ uIcc a b, g x ≠ p ∧ DifferentiableAt ℂ F (g x)) :
    (∫ x in a..b, principalPartRemoved F p c (g x)) =
      (∫ x in a..b, F (g x)) - c * (∫ x in a..b, (g x - p)⁻¹) := by
  have hf : ContinuousOn (fun x ↦ F (g x)) (uIcc a b) := fun x hx ↦
    ((h x hx).2.continuousAt.comp hg.continuousAt).continuousWithinAt
  have hi : ContinuousOn (fun x ↦ c * (g x - p)⁻¹) (uIcc a b) := fun x hx ↦
    (continuousAt_const.mul ((hg.continuousAt.sub_const p).inv₀
      (sub_ne_zero.mpr (h x hx).1))).continuousWithinAt
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub
    hf.intervalIntegrable hi.intervalIntegrable]
  exact intervalIntegral.integral_congr fun x hx ↦ remove_principal_eq F c (h x hx).1

variable {a b l u : ℝ}

private lemma remove_boundary (F : ℂ → ℂ) (c : ℂ) (hp : p.re ∈ Ioo a b)
    (hq : p.im ∈ Ioo l u)
    (hx : ∀ x ∈ uIcc a b, ∀ y ∈ uIcc l u, (x = a ∨ x = b ∨ y = l ∨ y = u) →
      (x : ℂ) + y * Complex.I ≠ p ∧ DifferentiableAt ℂ F (x + y * Complex.I)) :
    boundaryIntegral (principalPartRemoved F p c) a b l u =
      boundaryIntegral F a b l u - (2 * Real.pi * Complex.I) * c := by
  have h₁ := remove_line F c (fun x : ℝ ↦ x + l * Complex.I) (by fun_prop)
    (fun x h ↦ hx x h l left_mem_uIcc (by simp))
  have h₂ := remove_line F c (fun x : ℝ ↦ x + u * Complex.I) (by fun_prop)
    (fun x h ↦ hx x h u right_mem_uIcc (by simp))
  have h₃ := remove_line F c (fun y : ℝ ↦ b + y * Complex.I) (by fun_prop)
    (fun y h ↦ hx b right_mem_uIcc y h (by simp))
  have h₄ := remove_line F c (fun y : ℝ ↦ a + y * Complex.I) (by fun_prop)
    (fun y h ↦ hx a left_mem_uIcc y h (by simp))
  rw [← boundary_inv hp hq]
  unfold boundaryIntegral vertical
  rw [h₁,h₂,h₃,h₄]
  ring

end Subtract

end SquarefreeMean

namespace SquarefreeMean
section Residues

open Set Metric Bornology Asymptotics


variable {ι : Type*} {p : ι → ℂ} {a b l u : ℝ} {F : ℂ → ℂ}

private lemma box_near {B : Finset ι} {q : ℂ}
    (hx : q.re ∈ Ioo a b) (hy : q.im ∈ Ioo l u) (h : ∀ j ∈ B, q ≠ p j)
    (hd : ∀ z : ℂ, z.re ∈ Icc a b → z.im ∈ Icc l u → z ≠ q →
      (∀ j ∈ B, z ≠ p j) → DifferentiableAt ℂ F z) :
    ∀ᶠ z in 𝓝[≠] q, DifferentiableAt ℂ F z := by
  have he : ∀ᶠ z in 𝓝 q, ∀ j ∈ B, z ≠ p j :=
    (eventually_all_finset B).mpr fun j hj ↦ eventually_ne_nhds (h j hj)
  have h₁ := (Complex.continuous_re.tendsto q).eventually (isOpen_Ioo.eventually_mem hx)
  have h₂ := (Complex.continuous_im.tendsto q).eventually (isOpen_Ioo.eventually_mem hy)
  rw [eventually_nhdsWithin_iff]
  filter_upwards [he,h₁,h₂] with z hz hz₁ hz₂
  exact fun hn ↦ hd z (Ioo_subset_Icc_self hz₁) (Ioo_subset_Icc_self hz₂) hn hz

private lemma edge_avoid (B : Finset ι)
    (hp : ∀ i ∈ B, (p i).re ∈ Ioo a b ∧ (p i).im ∈ Ioo l u)
    (x y : ℝ) (he : x = a ∨ x = b ∨ y = l ∨ y = u) :
    ∀ i ∈ B, (x : ℂ) + y * Complex.I ≠ p i := by
  intro i hi h
  have h₁ := (hp i hi).1
  have h₂ := (hp i hi).2
  rw [← h] at h₁ h₂
  simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.mul_I_re, Complex.mul_I_im, neg_zero, zero_add, add_zero, mem_Ioo] at h₁ h₂
  rcases he with h | h | h | h <;> linarith

/-- The finite simple-pole residue formula on a rectangle, with the
normalization furnished by integration of two logarithm branches. -/
theorem rectangle_residues (B : Finset ι) (c : ι → ℂ) (hpi : Function.Injective p)
    (hab : a ≤ b) (hlu : l ≤ u)
    (hp : ∀ i ∈ B, (p i).re ∈ Ioo a b ∧ (p i).im ∈ Ioo l u)
    (hd : ∀ z : ℂ, z.re ∈ Icc a b → z.im ∈ Icc l u →
      (∀ i ∈ B, z ≠ p i) → DifferentiableAt ℂ F z)
    (hr : ∀ i ∈ B, Tendsto (fun z ↦ (z - p i) * F z) (𝓝[≠] (p i)) (𝓝 (c i))) :
    boundaryIntegral F a b l u = (2 * Real.pi * Complex.I) * ∑ i ∈ B, c i := by
  classical
  induction B using Finset.induction_on generalizing F with
  | empty =>
    have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn F ⟨a,l⟩ ⟨b,u⟩
      fun z hz ↦ (hd z (by simpa only [uIcc_of_le hab] using (Complex.mem_reProdIm.mp hz).1)
        (by simpa only [uIcc_of_le hlu] using (Complex.mem_reProdIm.mp hz).2)
        (by simp)).differentiableWithinAt
    simpa only [boundaryIntegral, vertical, smul_eq_mul, Finset.sum_empty, mul_zero] using h
  | @insert i B hi ih =>
    have hh := hp i (Finset.mem_insert_self _ _)
    have hne : ∀ j ∈ B, p i ≠ p j :=
      fun j hj h ↦ hi ((hpi h).symm ▸ hj)
    have hf : ∀ z : ℂ, z.re ∈ Icc a b → z.im ∈ Icc l u → z ≠ p i →
        (∀ j ∈ B, z ≠ p j) → DifferentiableAt ℂ F z :=
      fun z hz hu hn he ↦ hd z hz hu ((Finset.forall_mem_insert _ _ _).mpr ⟨hn,he⟩)
    have hg := remove_principal_center (box_near hh.1 hh.2 hne hf)
      (hr i (Finset.mem_insert_self _ _))
    have hk := ih (F := principalPartRemoved F (p i) (c i))
      (fun j hj ↦ hp j (Finset.mem_insert_of_mem hj))
      (fun z hz hu he ↦ by
        by_cases h : z = p i
        · exact h.symm ▸ hg
        · exact remove_principal_diff (hf z hz hu h he) _ h)
      (fun j hj ↦ remove_principal_other (hne j hj).symm _
        (hr j (Finset.mem_insert_of_mem hj)))
    have hw := remove_boundary F (c i) hh.1 hh.2 fun x hx y hy he ↦ by
      have h := edge_avoid _ hp x y he
      have hr' : ((x : ℂ) + y * Complex.I).re ∈ Icc a b := by
        simpa [uIcc_of_le hab] using hx
      have hi' : ((x : ℂ) + y * Complex.I).im ∈ Icc l u := by
        simpa [uIcc_of_le hlu] using hy
      exact ⟨h _ (Finset.mem_insert_self _ _),hd _ hr' hi' h⟩
    rw [hw,sub_eq_iff_eq_add] at hk
    rw [hk, Finset.sum_insert hi, mul_add, add_comm]

end Residues

end SquarefreeMean

namespace SquarefreeMean
section Edges

open Set Metric Bornology Asymptotics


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
  classical
  obtain ⟨y,B,hy,hB,h⟩ := he
  let J (n : ℕ) := (hfin (y n)).toFinset
  have ht : Tendsto J atTop atTop := by
    refine tendsto_atTop.mpr fun s ↦ ?_
    have hh : ∀ᶠ n in atTop, ∀ i ∈ s, |(p i).im| < y n :=
      (eventually_all_finset s).mpr fun i _ ↦ hy.eventually (eventually_gt_atTop _)
    exact hh.mono fun n hn ↦ fun i hi ↦
      (hfin _).mem_toFinset.mpr (hn i hi)
  have hi : Tendsto (fun n ↦ ∑ i ∈ J n, c i) atTop (𝓝 (∑' i, c i)) :=
    (show Tendsto (fun s : Finset ι ↦ ∑ i ∈ s, c i) atTop _ from hs.hasSum).comp ht
  have hh (n : ℕ) : boundaryIntegral F a b (-y n) (y n) =
      2 * Real.pi * Complex.I * ∑ i ∈ J n, c i := by
    refine rectangle_residues _ c hpi hab (by linarith [(h n).1]) ?_ ?_ (fun i _ ↦ hr i)
    · exact fun i hi ↦ ⟨hp i,abs_lt.mp ((hfin _).mem_toFinset.mp hi)⟩
    · intro z hz hu hv
      refine hd z hz fun i hi ↦ hv i ?_ hi
      have hle : |(p i).im| ≤ y n := abs_le.mpr (hi ▸ hu)
      exact (hfin _).mem_toFinset.mpr (hle.lt_of_ne ((h n).2.1 i))
  have hlo := edges_vanish (F := F) (y := fun n ↦ -y n) hab hB fun n x hx ↦ (h n).2.2 x hx |>.2
  have hup := edges_vanish (F := F) (y := y) hab hB fun n x hx ↦ (h n).2.2 x hx |>.1
  have hm : Tendsto (fun n ↦ -y n) atTop atBot := tendsto_neg_atTop_atBot.comp hy
  have hu := intervalIntegral_tendsto_integral ha hm hy
  have hv := intervalIntegral_tendsto_integral hb hm hy
  have hk := (((hlo.sub hup).add (hv.const_mul Complex.I)).sub (hu.const_mul Complex.I))
  have hw := tendsto_nhds_unique hk (hi.const_mul (2 * Real.pi * Complex.I) |>.congr
    fun n ↦ (hh n).symm)
  rw [sub_zero, zero_add, ← mul_sub, mul_comm (2 * (Real.pi : ℂ)), mul_assoc] at hw
  exact mul_left_cancel₀ Complex.I_ne_zero hw

end Edges

end SquarefreeMean

namespace SquarefreeMean
section Pole

open Set Metric Bornology Asymptotics


/-- The image of a nontrivial zeta zero in the Fourier coordinate. -/
def spectralPole (ρ : ZeroZeta) : ℂ := (ρ.val / 2 - 1 / 4) / ↑(2 * Real.pi)

/-- This line corresponds to real part 1/8 in the zeta variable. -/
def leftLine : ℝ := (-1 / 8) / (2 * Real.pi)

def mirror (T : ℝ) (z : ℂ) : ℂ := ↑(2 * diagonal T) - conj z

/-- The product is holomorphic off the poles in the reflected strip. -/
def reflectedProduct (μ : Measure ℝ) (T : ℝ) (z : ℂ) : ℂ :=
  spectrum μ T z * conj (spectrum μ T (mirror T z))

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {T : ℝ}

private lemma tau_ne : (↑(2 * Real.pi) : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (by positivity)

private lemma pole_image (ρ : ZeroZeta) : spectralPoint (spectralPole ρ) = ρ.val / 2 := by
  rw [spectralPoint, spectralPole, mul_div_cancel₀ _ tau_ne, add_sub_cancel]

private lemma injective_point : Function.Injective spectralPoint :=
  fun _ _ h ↦ mul_left_cancel₀ tau_ne (add_left_cancel h)

private lemma injective_pole : Function.Injective spectralPole := fun x y h ↦ by
  have he := congrArg spectralPoint h
  rw [pole_image, pole_image] at he
  exact Subtype.ext ((div_left_inj' (two_ne_zero (α := ℂ))).mp he)

private lemma pole_re (rh : RiemannHypothesis) (ρ : ZeroZeta) : (spectralPole ρ).re = 0 := by
  rw [spectralPole, Complex.div_ofReal_re, Complex.sub_re, Complex.div_ofNat_re, critical rh]
  norm_num

private lemma finite_poles (rh : RiemannHypothesis) (Y : ℝ) :
    {ρ | |(spectralPole ρ).im| < Y}.Finite := by
  have hB := (isCompact_closedBall (0 : ℂ) (1 + 4 * Real.pi * Y)).inter_riemannZetaZeros_finite
  have hval : Function.Injective (fun ρ : ZeroZeta ↦ ρ.val) := Subtype.val_injective
  apply (hB.preimage hval.injOn).subset
  intro ρ hρ
  change |(spectralPole ρ).im| < Y at hρ
  rw [spectralPole, Complex.div_ofReal_im, Complex.sub_im, Complex.div_ofNat_im,
    Complex.div_ofNat_im, Complex.one_im, zero_div, sub_zero, abs_div, abs_div,
    abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos (by positivity : 0 < 2 * Real.pi),
    div_lt_iff₀ (by positivity)] at hρ
  refine ⟨?_,ρ.property.1⟩
  rw [mem_closedBall,dist_zero_right]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [critical rh,abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  linarith

private lemma left_point {z : ℂ} (hz : leftLine ≤ z.re) : 0 < (spectralPoint z).re := by
  have h := (div_le_iff₀ (by positivity : 0 < 2 * Real.pi)).mp hz
  rw [spectral_re]
  linarith

private lemma spectral_regular (z : ℂ) (hz : leftLine ≤ z.re)
    (hn : ∀ ρ, z ≠ spectralPole ρ) : zetaScale (2 * spectralPoint z) ≠ 0 := by
  have hp : 0 < (2 * spectralPoint z).re := by
    simp
    linarith [left_point hz]
  have h0 : 2 * spectralPoint z ≠ 0 := fun e ↦ by simp [e] at hp
  by_cases h1 : 2 * spectralPoint z = 1
  · exact h1.symm ▸ zeta_scale_one
  intro h
  rw [scale_eq h1,div_eq_zero_iff] at h
  have hu := (mul_eq_zero.mp (h.resolve_right (pow_ne_zero _ h0))).resolve_left
    (sub_ne_zero.mpr h1)
  refine hn (toZero _ hu hp) (injective_point ?_)
  rw [pole_image]
  exact (mul_div_cancel_left₀ (spectralPoint z) (two_ne_zero (α := ℂ))).symm

private lemma spectral_off_poles (hm : ∀ᵐ v ∂μ, v ∈ Icc (0 : ℝ) 1) (ht : 0 ≤ T)
    (z : ℂ) (hz : leftLine ≤ z.re) (hn : ∀ ρ, z ≠ spectralPole ρ) :
    DifferentiableAt ℂ (spectrum μ T) z :=
  have hd := analyticSquare_diff_of (left_point hz) (spectral_regular z hz hn)
  (hd.mul (multiplier_diff hm ht _)).comp z (show DifferentiableAt ℂ spectralPoint z by
    unfold spectralPoint; fun_prop)

private lemma mirror_diff (rh : RiemannHypothesis) (hm : ∀ᵐ v ∂μ, v ∈ Icc (0 : ℝ) 1) (ht : 0 < T)
    {z : ℂ} (hz : z.re ≤ diagonal T) :
    DifferentiableAt ℂ (fun w ↦ conj (spectrum μ T (mirror T w))) z := by
  have ha : 0 < diagonal T := by unfold diagonal; positivity
  have hp : 0 < (mirror T z).re := by
    simp only [mirror, Complex.sub_re, Complex.ofReal_re, Complex.conj_re]
    linarith
  have h : DifferentiableAt ℂ (fun w ↦ spectrum μ T (↑(2 * diagonal T) - w)) (conj z) :=
    (spectrum_diff rh hm ht.le hp).comp (f := fun w : ℂ ↦ ↑(2 * diagonal T) - w)
      (conj z) (differentiableAt_id.const_sub _)
  exact differentiableAt_conj_conj_iff.mpr h

end Pole

end SquarefreeMean

namespace SquarefreeMean
section ResidueImage

open Set Metric Bornology Asymptotics


variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {T : ℝ}

private lemma near_pole (ρ : ZeroZeta) :
    Tendsto spectralPoint (𝓝[≠] (spectralPole ρ)) (𝓝 (ρ.val / 2)) ∧
    Tendsto (fun z ↦ 2 * spectralPoint z) (𝓝[≠] (spectralPole ρ)) (𝓝[≠] ρ.val) := by
  have h : Tendsto spectralPoint (𝓝[≠] (spectralPole ρ)) (𝓝 (ρ.val / 2)) := by
    rw [← pole_image ρ]
    exact ((show Continuous spectralPoint by unfold spectralPoint; fun_prop).tendsto
      _).mono_left nhdsWithin_le_nhds
  refine ⟨h,tendsto_nhdsWithin_iff.mpr ⟨by simpa only [mul_div_cancel₀ _ (two_ne_zero
    (α := ℂ))] using! (h.const_mul 2), ?_⟩⟩
  filter_upwards [self_mem_nhdsWithin] with z (hz : z ≠ spectralPole ρ)
  intro e
  refine hz (injective_point ?_)
  rw [pole_image, ← e, mul_div_cancel_left₀ _ two_ne_zero]

private lemma bare_residue (hc : Conditions) (ρ : ZeroZeta) :
    Tendsto (fun z ↦ (spectralPoint z - ρ.val / 2) * analyticSquare (spectralPoint z))
      (𝓝[≠] (spectralPole ρ)) (𝓝 (coefficient ρ)) := by
  obtain ⟨hs,hu⟩ := near_pole ρ
  have hz : (ρ.val / 2).re = 1 / 4 := by rw [Complex.div_ofNat_re, critical hc.1]; norm_num
  have hn : ρ.val / 2 ≠ 1 := fun e ↦ by norm_num [e] at hz
  have h0 : ρ.val / 2 ≠ 0 := fun e ↦ by norm_num [e] at hz
  have hi := (residue_limit hc.1 hc.2.1 ρ).comp hu
  have hj := (hs.sub_const (ρ.val / 2)).mul
    ((tendsto_const_nhds (x := (riemannZeta 2)⁻¹)).div (hs.sub_const 1) (sub_ne_zero.mpr hn))
  rw [sub_self,zero_mul] at hj
  have hk := hi.sub hj
  rw [sub_zero] at hk
  have hd := (differentiableAt_riemannZeta ρ.property.2.2).hasDerivAt.eventually_ne
    (c := 0) (hc.2.1 ρ)
  refine hk.congr' ?_
  filter_upwards [hu.eventually hd, hu.eventually ((eventually_ne_nhds ρ.property.2.2).filter_mono
    nhdsWithin_le_nhds), hs.eventually (eventually_ne_nhds h0),
    hs.eventually (eventually_ne_nhds hn)] with z h₁ h₂ h₃ h₄
  simp only [Function.comp_apply, mul_div_cancel_left₀ _ (two_ne_zero (α := ℂ)),
    analyticSquare_eq h₃ h₄ h₂ h₁, corrected, mul_sub, Pi.div_apply]

private lemma spectrum_residue (hc : Conditions) (hm : ∀ᵐ v ∂μ, v ∈ Icc (0 : ℝ) 1)
    (ht : 0 ≤ T) (ρ : ZeroZeta) :
    Tendsto (fun z ↦ (z - spectralPole ρ) * spectrum μ T z) (𝓝[≠] (spectralPole ρ))
      (𝓝 (coefficient ρ * multiplier μ T (ρ.val / 2) / ↑(2 * Real.pi))) := by
  have h := ((bare_residue hc ρ).mul
    ((multiplier_diff hm ht _).continuousAt.tendsto.comp (near_pole ρ).1)).div_const
    (↑(2 * Real.pi) : ℂ)
  refine h.congr fun z ↦ ?_
  have hh : spectralPoint z - ρ.val / 2 = ↑(2 * Real.pi) * (z - spectralPole ρ) := by
    rw [← pole_image, spectralPoint, spectralPoint]
    ring
  rw [hh, Function.comp_apply, spectrum, div_eq_iff tau_ne]
  ring

private lemma mirror_pole (rh : RiemannHypothesis) (T : ℝ) (ρ : ZeroZeta) :
    spectralPoint (mirror T (spectralPole ρ)) = samplePoint T ρ := by
  have h : conj (spectralPole ρ) = -spectralPole ρ := by
    apply Complex.ext <;> simp [pole_re rh]
  have he : (↑(2 * Real.pi) : ℂ) * ↑(2 * diagonal T) = (T : ℂ)⁻¹ := by
    rw [← Complex.ofReal_mul, mul_left_comm, diagonal_eq,
      mul_div_cancel₀ _ two_ne_zero, Complex.ofReal_inv]
  rw [samplePoint, ← pole_image, mirror, h, spectralPoint, spectralPoint, mul_sub, he]
  ring

private lemma product_residue (hc : Conditions) (hm : ∀ᵐ v ∂μ, v ∈ Icc (0 : ℝ) 1)
    (ht : 8 ≤ T) (ρ : ZeroZeta) :
    Tendsto (fun z ↦ (z - spectralPole ρ) * reflectedProduct μ T z) (𝓝[≠] (spectralPole ρ))
      (𝓝 (reflectedTerm μ T ρ / ↑(2 * Real.pi))) := by
  have hp : 0 < T := by linarith
  have h : (spectralPole ρ).re ≤ diagonal T := by
    rw [pole_re hc.1]
    unfold diagonal
    positivity
  have hu := (spectrum_residue hc hm hp.le ρ).mul
    ((mirror_diff hc.1 hm hp h).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  obtain ⟨h0,h1,h2,hn⟩ := sample_regular_core hc.1 ρ ht
  simpa only [spectrum,mirror_pole hc.1, analyticSquare_eq h0 h1 h2 hn, div_mul_eq_mul_div,
    reflectedTerm, reflectedProduct, mul_assoc] using! hu

private lemma reflected_summable (hc : Conditions) (hm : ∀ᵐ v ∂μ, v ∈ Icc (0 : ℝ) 1)
    (hd : MultiplierDecay μ) : ∀ᶠ T in atTop, Summable (reflectedTerm μ T) := by
  obtain ⟨b,hb,he⟩ := reflected_domination hc hm (shift_bounds hc.1 hc.2.1) hd
  filter_upwards [he,eventually_gt_atTop 0] with T hh ht
  have hu := hb.of_norm_bounded hh
  simpa only [div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr ht.ne')] using!
    hu.mul_right (T : ℂ)

end ResidueImage

end SquarefreeMean

namespace SquarefreeMean
section Push

open Set Metric Bornology Asymptotics


/-- Local decay on the horizontal edges for fixed T, and a uniform
absolute bound for the vertical integral on the left. -/
def ReflectedBounds (μ : Measure ℝ) : Prop :=
  ∃ C : ℝ, ∀ᶠ T in atTop,
    EdgeDecay spectralPole (reflectedProduct μ T) leftLine (diagonal T) ∧
    Integrable (vertical (reflectedProduct μ T) leftLine) ∧
    (∫ y, ‖vertical (reflectedProduct μ T) leftLine y‖) ≤ C

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {T : ℝ}

private lemma mirror_fixed (T y : ℝ) :
    mirror T (diagonal T + y * Complex.I) = diagonal T + y * Complex.I := by
  unfold mirror
  simp only [Complex.ofReal_mul, Complex.ofReal_ofNat, map_add, map_mul, Complex.conj_ofReal,
    Complex.conj_I]
  ring

private lemma right_product (μ : Measure ℝ) (T : ℝ) :
    vertical (reflectedProduct μ T) (diagonal T) =
      fun y ↦ (↑(‖vertical (spectrum μ T) (diagonal T) y‖ ^ 2) : ℂ) := by
  funext y
  rw [vertical, reflectedProduct, mirror_fixed, Complex.mul_conj, Complex.normSq_eq_norm_sq, vertical]

private lemma left_neg : leftLine < 0 :=
  div_neg_of_neg_of_pos (by norm_num) (by positivity)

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
  have hp : 0 < T := by linarith
  have ha : 0 < diagonal T := by unfold diagonal; positivity
  have hr (ρ : ZeroZeta) : (spectralPole ρ).re ∈ Ioo leftLine (diagonal T) := by
    rw [pole_re hc.1]
    exact ⟨left_neg,ha⟩
  have hk : Integrable (vertical (reflectedProduct μ T) (diagonal T)) := by
    rw [right_product]
    exact (whole_energy hc.1 hm (by linarith) hs).2.1.ofReal
  have hu := shift_across_poles _ (hh.div_const (↑(2 * Real.pi) : ℂ))
    (left_neg.trans ha).le injective_pole hr (finite_poles hc.1)
    (F := reflectedProduct μ T) (fun z hz hn ↦
      (spectral_off_poles hm hp.le z hz.1 hn).mul (mirror_diff hc.1 hm hp hz.2))
    (product_residue hc hm ht) hi hk he
  rw [right_product,integral_complex_ofReal,tsum_div_const,← Complex.ofReal_ofNat (n := 2),
    ← Complex.ofReal_mul,mul_div_cancel₀ _ tau_ne] at hu
  exact hu

/-- The edge estimates imply the transform-side reflected identity. -/
theorem reflection_from_edges (hc : Conditions) [NullSingletonClass μ]
    (hm : ∀ᵐ v ∂μ, v ∈ Icc (0 : ℝ) 1) (hd : MultiplierDecay μ)
    (hs : ∀ᶠ T in atTop, PositiveStrips μ T) (hb : ReflectedBounds μ) :
    SpectralReflection μ := by
  obtain ⟨C,hC⟩ := hb
  refine ⟨C,?_⟩
  filter_upwards [hC,hs,reflected_summable hc hm hd,eventually_ge_atTop 8]
    with T ⟨he,hi,hu⟩ hp hh ht
  have hv := congrArg Complex.re (reflected_shift hc hm ht hp hh he hi)
  rw [Complex.sub_re, Complex.ofReal_re, sub_eq_iff_eq_add, add_comm, ← sub_eq_iff_eq_add] at hv
  rw [hv]
  exact (Complex.abs_re_le_norm _).trans ((norm_integral_le_integral_norm _).trans hu)

/-- A sufficient input consisting entirely of growth, decay and
integrability estimates for the two analytic transforms. -/
def BoundaryInput : Prop :=
  ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ NullSingletonClass μ ∧
    (∀ᵐ v ∂μ, v ∈ Icc (0 : ℝ) 1) ∧ MultiplierDecay μ ∧
    (∀ᶠ T in atTop, PositiveStrips μ T) ∧ ReflectedBounds μ

private lemma boundary_spectral (hc : Conditions) (h : BoundaryInput) : SpectralInput :=
  h.elim fun μ ⟨hp,ha,hm,hd,hs,hb⟩ ↦
    letI := hp
    letI := ha
    ⟨μ,hp,ha,hm,hd,hs,reflection_from_edges hc hm hd hs hb⟩

/-- The criterion with only explicit contour estimates in the finite direction. -/
theorem criterion_from_edges (ha : Conditions → BoundaryInput) :
    (Conditions → Tendsto logMean atTop (𝓝 (∑' ρ, ‖coefficient ρ‖ ^ 2))) ∧
    (¬ Conditions → Tendsto logMean atTop atTop) ∧
    (∀ X : ℕ → ℝ, Tendsto X atTop atTop → ∀ C : ℝ,
      (∃ᶠ j in atTop, logMean (X j) ≤ C) →
        Conditions ∧ Tendsto logMean atTop (𝓝 (∑' ρ, ‖coefficient ρ‖ ^ 2))) :=
  criterion_from_spectrum fun hc ↦ boundary_spectral hc (ha hc)

end Push

end SquarefreeMean

namespace SquarefreeMean
section Growth

open Set Metric Bornology Asymptotics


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

variable {μ : Measure ℝ} {T a C : ℝ}

private lemma right_pos : 0 < rightLine := by unfold rightLine; positivity

private lemma rapid_first (rh : RiemannHypothesis) (hr : Rapid μ) : MultiplierDecay μ := by
  obtain ⟨D,hD,hd⟩ := hr 1
  refine ⟨max 1 ((2 + 4 * Real.pi) * D),le_max_left _ _,?_⟩
  filter_upwards [eventually_ge_atTop 1] with T ht ρ
  have h := hd T ht (spectralPole ρ) (by rw [pole_re rh]; exact ⟨left_neg.le,right_pos.le⟩)
  rw [pole_image,pow_one,pow_one] at h
  have hi : 2 + |ρ.val.im| ≤ (2 + 4 * Real.pi) * (1 + |(spectralPole ρ).im|) := by
    have hu : |ρ.val.im| = 4 * Real.pi * |(spectralPole ρ).im| := by
      rw [spectralPole,Complex.div_ofReal_im,Complex.sub_im,Complex.div_ofNat_im,
        Complex.div_ofNat_im,Complex.one_im,zero_div,sub_zero,abs_div,abs_div,
        abs_of_pos (by norm_num : (0 : ℝ) < 2),abs_of_pos (by positivity : 0 < 2 * Real.pi)]
      field_simp
      ring
    linarith [Real.pi_pos,abs_nonneg (spectralPole ρ).im]
  refine le_trans ?_ (le_max_right _ _)
  rw [← mul_div_assoc,div_le_iff₀ (Real.exp_pos _),mul_assoc]
  exact (mul_le_mul_of_nonneg_left hi (norm_nonneg _)).trans (by
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left h (by positivity))

private lemma rapid_absorb (hr : Rapid μ) (ht : 1 ≤ T) (n : ℕ) (hC : 0 ≤ C) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z : ℂ, z.re ∈ Icc leftLine rightLine →
      ‖zetaValue z‖ ≤ C * (1 + |z.im|) ^ n →
        ‖spectrum μ T z‖ ≤ M / (1 + |z.im|) ^ 2 := by
  obtain ⟨D,hD,hd⟩ := hr (n + 2)
  refine ⟨C * (D * (Real.exp T) ^ (n + 2)), by positivity, fun z hz h ↦ ?_⟩
  have hu := hd T ht z hz
  rw [pow_add] at hu
  rw [spectrum,norm_mul,le_div_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (norm_nonneg _))
    (by positivity)).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hu hC)
  ring

private lemma inv_sq_int (M : ℝ) : Integrable (fun y : ℝ ↦ M / (1 + |y|) ^ 2) := by
  have h := (integrable_one_add_norm (μ := (volume : Measure ℝ)) (r := 2)
    (by norm_num)).const_mul M
  simpa only [Real.norm_eq_abs, Real.rpow_neg (by positivity : (0 : ℝ) ≤ 1 + |(_ : ℝ)|),
    Real.rpow_two, div_eq_mul_inv] using! h

private lemma inv_sq_limit {Y : ℕ → ℝ} (M : ℝ) (hy : Tendsto Y atTop atTop) :
    Tendsto (fun k ↦ M / (1 + Y k) ^ 2) atTop (𝓝 0) := by
  have h := tendsto_atTop_mono (fun k ↦ le_add_of_nonneg_left (zero_le_one' ℝ) :
    ∀ k, Y k ≤ 1 + Y k) hy
  exact tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).comp h)

private lemma strip_decay_of_growth [IsProbabilityMeasure μ] (rh : RiemannHypothesis)
    (hm : ∀ᵐ v ∂μ, v ∈ Icc (0 : ℝ) 1) (hr : Rapid μ) (hg : StripGrowth) (ht : 1 ≤ T)
    (ha : a ∈ Ioc (0 : ℝ) rightLine) : StripDecay (spectrum μ T) a rightLine := by
  obtain ⟨n,C,hC,h⟩ := hg a ha
  obtain ⟨M,_,hb⟩ := rapid_absorb hr ht n hC
  have hu (x : ℝ) (hx : x ∈ Icc a rightLine) (y : ℝ) :
      ‖vertical (spectrum μ T) x y‖ ≤ M / (1 + |y|) ^ 2 := by
    have hz : ((x : ℂ) + y * Complex.I).re ∈ Icc a rightLine := by simpa using hx
    have hi : leftLine ≤ a := left_neg.le.trans ha.1.le
    simpa [vertical] using hb _ ⟨hi.trans hz.1,hz.2⟩ (h _ hz)
  have hi (x : ℝ) (hx : x ∈ Icc a rightLine) : Integrable (vertical (spectrum μ T) x) := by
    have hc : Continuous (vertical (spectrum μ T) x) :=
      continuous_iff_continuousAt.mpr fun y ↦
        have hz : 0 < ((x : ℂ) + y * Complex.I).re := by simpa using ha.1.trans_le hx.1
        (spectrum_diff rh hm (zero_le_one.trans ht) hz).continuousAt.comp
          (f := fun y : ℝ ↦ (x : ℂ) + y * Complex.I) (by fun_prop)
    exact (inv_sq_int M).mono' hc.aestronglyMeasurable (Eventually.of_forall (hu x hx))
  refine ⟨hi _ (left_mem_Icc.mpr ha.2),hi _ (right_mem_Icc.mpr ha.2),
    fun n ↦ n, fun n ↦ M / (1 + n) ^ 2, tendsto_natCast_atTop_atTop,
    inv_sq_limit _ tendsto_natCast_atTop_atTop, fun k x hx ↦ ?_⟩
  constructor
  · simpa [vertical] using hu x hx k
  · simpa [vertical] using hu x hx (-k)

end Growth

end SquarefreeMean

namespace SquarefreeMean
section GrowthEdges

open Set Metric Bornology Asymptotics


variable {μ : Measure ℝ} {T : ℝ}

private lemma diag_small (ht : 8 ≤ T) :
    0 < diagonal T ∧ diagonal T ≤ rightLine ∧ 2 * diagonal T ≤ -leftLine := by
  have hp : 0 < T := by linarith
  have hi : T⁻¹ ≤ 1 / 8 := by
    simpa only [one_div] using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 8) ht
  unfold diagonal rightLine leftLine
  rw [← mul_div_assoc,← neg_div]
  exact ⟨by positivity,div_le_div_of_nonneg_right (by linarith) (by positivity),
    div_le_div_of_nonneg_right (by linarith) (by positivity)⟩

private lemma mirror_re (T : ℝ) (z : ℂ) : (mirror T z).re = 2 * diagonal T - z.re := by
  simp [mirror]

private lemma mirror_im (T : ℝ) (z : ℂ) : (mirror T z).im = z.im := by simp [mirror]

private lemma reflected_strip (ht : 8 ≤ T) {z : ℂ} (hz : z.re ∈ Icc leftLine (diagonal T)) :
    z.re ∈ Icc leftLine rightLine ∧ (mirror T z).re ∈ Icc leftLine rightLine := by
  obtain ⟨ha,hb,hc⟩ := diag_small ht
  have he : -2 * leftLine ≤ rightLine := by
    unfold leftLine rightLine
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
  rw [mirror_re]
  exact ⟨⟨hz.1,hz.2.trans hb⟩,⟨by linarith [hz.2,left_neg],by linarith [hz.1]⟩⟩

private lemma reflected_edges_of_growth (hr : Rapid μ) (hg : HeightGrowth) (ht : 8 ≤ T) :
    EdgeDecay spectralPole (reflectedProduct μ T) leftLine (diagonal T) := by
  obtain ⟨n,C,hC,y,hy,h⟩ := hg
  obtain ⟨M,_,hb⟩ := rapid_absorb hr (by linarith : 1 ≤ T) n hC
  let B := fun k ↦ M / (1 + y k) ^ 2
  have hB : Tendsto B atTop (𝓝 0) := inv_sq_limit M hy
  refine ⟨y,fun k ↦ B k * B k,hy,by simpa using hB.mul hB,fun k ↦
    ⟨(h k).1,(h k).2.1,fun x hx ↦ ?_⟩⟩
  have hw (z : ℂ) (hz : z.re ∈ Icc leftLine rightLine) (hi : |z.im| = y k) :
      ‖spectrum μ T z‖ ≤ B k := by
    simpa only [hi,B] using hb _ hz ((h k).2.2 _ hz hi)
  have hu (z : ℂ) (hz : z.re ∈ Icc leftLine (diagonal T)) (hi : |z.im| = y k) :
      ‖reflectedProduct μ T z‖ ≤ B k * B k := by
    obtain ⟨ha,hb'⟩ := reflected_strip ht hz
    rw [reflectedProduct,norm_mul,Complex.norm_conj]
    exact mul_le_mul (hw z ha hi) (hw _ hb' (by rw [mirror_im,hi])) (norm_nonneg _)
      ((norm_nonneg _).trans (hw z ha hi))
  exact ⟨hu _ (by simpa using hx) (by simp [(h k).1.le]),
    hu _ (by simpa using hx) (by simp [(h k).1.le])⟩

private lemma reflected_left_bound (hr : Rapid μ) (hd : SideDecay) :
    ∃ g : ℝ → ℝ, Integrable g ∧ ∀ T : ℝ, 16 ≤ T → ∀ y,
      ‖vertical (reflectedProduct μ T) leftLine y‖ ≤ g y := by
  obtain ⟨C,hC,h⟩ := hd
  obtain ⟨D,hD,hb⟩ := hr 0
  refine ⟨fun y ↦ (C * D) ^ 2 * (1 + |y|) ^ (-(3 / 2 : ℝ)),?_,fun T ht y ↦ ?_⟩
  · simpa only [Real.norm_eq_abs] using!
      (integrable_one_add_norm (μ := (volume : Measure ℝ)) (r := 3 / 2)
        (by norm_num)).const_mul ((C * D) ^ 2)
  let z : ℂ := leftLine + y * Complex.I
  have hz : z.re = leftLine := by simp [z]
  have hi : z.im = y := by simp [z]
  have h₀ : z.re ∈ Icc leftLine (diagonal T) := by
    rw [hz]
    exact ⟨le_rfl,(left_neg.trans (diag_small (by linarith : 8 ≤ T)).1).le⟩
  obtain ⟨ha,hb'⟩ := reflected_strip (by linarith : 8 ≤ T) h₀
  have hm : (mirror T z).re ∈ Icc (-leftLine) (-(3 / 2) * leftLine) := by
    rw [mirror_re,hz]
    have hi : T⁻¹ ≤ 1 / 16 := by
      simpa only [one_div] using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 16) ht
    have he : 2 * diagonal T ≤ (-leftLine) / 2 := by
      unfold diagonal leftLine
      rw [← mul_div_assoc, ← neg_div, div_right_comm]
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    exact ⟨by linarith [(diag_small (by linarith : 8 ≤ T)).1],by linarith⟩
  have hu (w : ℂ) (hw : w.re ∈ Icc leftLine rightLine) (hy : w.im = y)
      (he : w.re = leftLine ∨ w.re ∈ Icc (-leftLine) (-(3 / 2) * leftLine)) :
      ‖spectrum μ T w‖ ≤ C * D * (1 + |y|) ^ (-(3 / 4 : ℝ)) := by
    have hk := hb T (by linarith) w hw
    rw [pow_zero,pow_zero,mul_one,mul_one] at hk
    rw [spectrum,norm_mul,← hy,mul_right_comm C]
    exact mul_le_mul (h _ he) hk (norm_nonneg _) (by positivity)
  change ‖reflectedProduct μ T z‖ ≤ _
  rw [reflectedProduct,norm_mul,Complex.norm_conj]
  refine (mul_le_mul (hu _ ha hi (Or.inl hz))
    (hu _ hb' (by rw [mirror_im,hi]) (Or.inr hm)) (norm_nonneg _) (by positivity)).trans_eq ?_
  rw [mul_mul_mul_comm,← sq,← Real.rpow_add (by positivity : 0 < 1 + |y|)]
  norm_num

private lemma reflected_bounds_of_growth [IsProbabilityMeasure μ] (rh : RiemannHypothesis)
    (hm : ∀ᵐ v ∂μ, v ∈ Icc (0 : ℝ) 1) (hr : Rapid μ) (hg : HeightGrowth) (hd : SideDecay) :
    ReflectedBounds μ := by
  obtain ⟨g,hi,h⟩ := reflected_left_bound hr hd
  refine ⟨∫ y, g y, ?_⟩
  filter_upwards [eventually_ge_atTop 16] with T ht'
  have ht : 8 ≤ T := by linarith
  have hp : 0 < T := by linarith
  have hc : Continuous (vertical (reflectedProduct μ T) leftLine) := by
    refine continuous_iff_continuousAt.mpr fun y ↦ ?_
    let z : ℂ := leftLine + y * Complex.I
    have hz : z.re = leftLine := by simp [z]
    have hn : ∀ ρ, z ≠ spectralPole ρ := fun ρ he ↦ by
      rw [he,pole_re rh] at hz
      exact left_neg.ne hz.symm
    have hv := (spectral_off_poles hm hp.le z hz.ge hn).mul
      (mirror_diff rh hm hp (by rw [hz]; exact (left_neg.trans (diag_small ht).1).le))
    exact hv.continuousAt.comp (f := fun y : ℝ ↦ (leftLine : ℂ) + y * Complex.I) (by fun_prop)
  have hu := hi.mono' hc.aestronglyMeasurable (Eventually.of_forall (h T ht'))
  exact ⟨reflected_edges_of_growth hr hg ht,hu,integral_mono hu.norm hi (h T ht')⟩

private lemma boundary_of_growth [IsProbabilityMeasure μ] [NullSingletonClass μ] (rh : RiemannHypothesis)
    (hm : ∀ᵐ v ∂μ, v ∈ Icc (0 : ℝ) 1) (hr : Rapid μ) (hs : StripGrowth)
    (hg : HeightGrowth) (hd : SideDecay) : BoundaryInput := by
  refine ⟨μ, inferInstance,inferInstance,hm,rapid_first rh hr,?_,
    reflected_bounds_of_growth rh hm hr hg hd⟩
  filter_upwards [eventually_ge_atTop 8] with T ht
  obtain ⟨ha,hb,_⟩ := diag_small ht
  exact ⟨strip_decay_of_growth rh hm hr hs (by linarith) ⟨ha,hb⟩,
    strip_decay_of_growth rh hm hr hs (by linarith) ⟨by positivity,by linarith⟩⟩

end GrowthEdges

end SquarefreeMean

namespace SquarefreeMean
section Rapid

open Set Metric Bornology Asymptotics


private def bumpTransform (q : ℝ → ℂ) (w : ℂ) : ℂ := ∫ x : ℝ, q x * Complex.exp (w * x)

variable {q : ℝ → ℂ}

private lemma bump_int (hq : Continuous q) (hs : tsupport q ⊆ Icc (0 : ℝ) 1)
    {g : ℝ → ℂ} (hg : Continuous g) : Integrable (q * g) :=
  (hq.mul hg).integrable_of_hasCompactSupport
    (HasCompactSupport.mul_right (HasCompactSupport.of_support_subset_isCompact
      isCompact_Icc ((subset_tsupport q).trans hs)))

private lemma bump_parts (hq : ContDiff ℝ (⊤ : ℕ∞) q) (hs : tsupport q ⊆ Icc (0 : ℝ) 1) (w : ℂ) :
    bumpTransform q w * w = -bumpTransform (deriv q) w := by
  let v (x : ℝ) := Complex.exp (w * x)
  let v' (x : ℝ) := v x * w
  obtain ⟨hd,hq'⟩ := contDiff_infty_iff_deriv.mp hq
  have hv (x : ℝ) : HasDerivAt v (v' x) x := by
    simpa only [mul_one,v,v'] using! ((real_deriv x).const_mul w).cexp
  have he := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := q) (u' := deriv q) (v := v) (v' := v') (fun x _ ↦ (hd x).hasDerivAt)
    (fun x _ ↦ hv x) (bump_int hq.continuous hs (by unfold v' v; fun_prop))
    (bump_int hq'.continuous (tsupport_deriv_subset.trans hs) (by unfold v; fun_prop))
    (bump_int hq.continuous hs (by unfold v; fun_prop))
  simpa only [bumpTransform,v',v,← mul_assoc,integral_mul_const] using! he

private lemma bump_estimate (n : ℕ) (hq : ContDiff ℝ (⊤ : ℕ∞) q) (hs : tsupport q ⊆ Icc (0 : ℝ) 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w : ℂ, w.re ≤ 1 → ‖bumpTransform q w‖ * ‖w‖ ^ n ≤ C := by
  induction n generalizing q with
  | zero =>
    have hi : Integrable q := hq.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact isCompact_Icc ((subset_tsupport q).trans hs))
    refine ⟨∫ x, ‖q x‖ * Real.exp 1, integral_nonneg (fun _ ↦ by positivity), fun w hw ↦ ?_⟩
    rw [pow_zero,mul_one,bumpTransform]
    refine norm_integral_le_of_norm_le (hi.norm.mul_const _) (Eventually.of_forall fun x ↦ ?_)
    rw [norm_mul,Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      mul_zero,sub_zero]
    by_cases h : q x = 0
    · simp [h]
    have hr := hs (subset_tsupport q (show x ∈ Function.support q from h))
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      ((mul_le_of_le_one_left hr.1 hw).trans hr.2)) (norm_nonneg _)
  | succ n ih =>
    obtain ⟨C,hC,h⟩ := ih (contDiff_infty_iff_deriv.mp hq).2 (tsupport_deriv_subset.trans hs)
    refine ⟨C,hC,fun w hw ↦ ?_⟩
    rw [pow_succ',← mul_assoc,← norm_mul,bump_parts hq hs,norm_neg]
    exact h w hw

private lemma bump_weighted (n : ℕ) (hq : ContDiff ℝ (⊤ : ℕ∞) q) (hs : tsupport q ⊆ Icc (0 : ℝ) 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w : ℂ, w.re ≤ 1 → ‖bumpTransform q w‖ * (max 1 ‖w‖) ^ n ≤ C := by
  obtain ⟨C,hC,h⟩ := bump_estimate n hq hs
  obtain ⟨D,_,h'⟩ := bump_estimate 0 hq hs
  refine ⟨max C D,hC.trans (le_max_left _ _),fun w hw ↦ ?_⟩
  rcases le_total 1 ‖w‖ with hi | hi
  · rw [max_eq_right hi]
    exact (h _ hw).trans (le_max_left _ _)
  · rw [max_eq_left hi,one_pow]
    have hh := h' _ hw
    rw [pow_zero] at hh
    exact hh.trans (le_max_right _ _)

private def scaledArgument (T : ℝ) (z : ℂ) : ℂ :=
  ↑(2 * Real.pi) * z * ↑(Real.exp (-T))

private lemma scaled_real {T : ℝ} (ht : 1 ≤ T) {z : ℂ} (hz : z.re ≤ rightLine) :
    (scaledArgument T z).re ≤ 1 := by
  have h : 2 * Real.pi * z.re ≤ 1 := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity : 0 < 2 * Real.pi)).mp hz
  simp only [scaledArgument,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,mul_zero,sub_zero]
  exact (mul_le_of_le_one_left (Real.exp_pos _).le h).trans
    (Real.exp_le_one_iff.mpr (by linarith))

private lemma scaled_bound {T : ℝ} (ht : 1 ≤ T) (z : ℂ) :
    1 + |z.im| ≤ max 1 ‖scaledArgument T z‖ * ((1 + (2 * Real.pi)⁻¹) * Real.exp T) := by
  have h : ‖z‖ = ‖scaledArgument T z‖ * ((2 * Real.pi)⁻¹ * Real.exp T) := by
    rw [scaledArgument,norm_mul,norm_mul,Complex.norm_of_nonneg (by positivity :
      0 ≤ 2 * Real.pi),Complex.norm_of_nonneg (Real.exp_pos _).le,Real.exp_neg]
    field_simp
  have h₁ := one_le_mul_of_one_le_of_one_le (le_max_left 1 ‖scaledArgument T z‖)
    (Real.one_le_exp_iff.mpr (zero_le_one.trans ht))
  have h₂ := (Complex.abs_im_le_norm z).trans_eq h
  have h₃ := h₂.trans <| mul_le_mul_of_nonneg_right (le_max_right 1 _) (by positivity)
  linarith

private lemma rapid_of_smooth {μ : Measure ℝ} (hq : ContDiff ℝ (⊤ : ℕ∞) q)
    (hs : tsupport q ⊆ Icc (0 : ℝ) 1)
    (he : ∀ T z, multiplier μ T (spectralPoint z) = bumpTransform q (scaledArgument T z)) :
    Rapid μ := by
  intro n
  obtain ⟨C,hC,h⟩ := bump_weighted n hq hs
  refine ⟨C * (1 + (2 * Real.pi)⁻¹) ^ n,by positivity,fun T ht z hz ↦ ?_⟩
  rw [he]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (scaled_bound ht z) n)
    (norm_nonneg _)).trans ?_
  rw [mul_pow,mul_pow,← mul_assoc,mul_assoc C]
  exact mul_le_mul_of_nonneg_right (h _ (scaled_real ht hz.2)) (by positivity)

end Rapid

end SquarefreeMean

namespace SquarefreeMean
section Kernel

open Set Metric Bornology Asymptotics


/-- Construction of a probability kernel satisfying (4), with no atomic part. -/
theorem kernel_exists :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ NullSingletonClass μ ∧
      (∀ᵐ v ∂μ, v ∈ Icc (0 : ℝ) 1) ∧ Rapid μ := by
  let f := (cutoff 0).normed volume
  let q := fun x ↦ (f x : ℂ)
  let w := fun x ↦ ENNReal.ofReal (f x)
  let μ := volume.withDensity w
  have hf : ContDiff ℝ (⊤ : ℕ∞) f := (cutoff 0).contDiff_normed
  have hi : Integrable f := (cutoff 0).integrable_normed
  have hn (x : ℝ) : 0 ≤ f x := (cutoff 0).nonneg_normed x
  have hw : Measurable w := hf.continuous.measurable.ennreal_ofReal
  have hs : tsupport f ⊆ Icc (0 : ℝ) 1 := by
    unfold f
    rw [ContDiffBump.tsupport_normed_eq, ← ContDiffBump.tsupport_eq]
    exact (support_cutoff 0).trans Ioo_subset_Icc_self
  have hq : ContDiff ℝ (⊤ : ℕ∞) q := Complex.ofRealCLM.contDiff.comp hf
  have hj : tsupport q ⊆ Icc (0 : ℝ) 1 :=
    closure_minimal (fun x hx ↦ hs (subset_tsupport f (show x ∈ Function.support f from
      fun e ↦ hx (by simp [q,e])))) isClosed_Icc
  refine ⟨μ,⟨?_⟩,⟨fun x ↦ withDensity_absolutelyContinuous volume w (measure_singleton x)⟩,
    (ae_withDensity_iff hw).mpr ?_,rapid_of_smooth hq hj ?_⟩
  · have he : (∫ x, f x) = 1 := (cutoff 0).integral_normed
    rw [show μ = volume.withDensity w from rfl,withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ]
    unfold w
    rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hn),he,
      ENNReal.ofReal_one]
  · exact Eventually.of_forall fun x hx ↦
      hs (subset_tsupport f (show x ∈ Function.support f from fun e ↦ hx (by simp [w,e])))
  · intro T z
    rw [multiplier,show μ = volume.withDensity w from rfl,
      integral_withDensity_eq_integral_toReal_smul hw
        (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top),bumpTransform]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp only [Complex.real_smul,w,ENNReal.toReal_ofReal (hn x),q,twist,spectralPoint,
      scaledArgument,Complex.ofReal_neg,Complex.ofReal_mul]
    congr 2
    ring

private lemma growth_suffices (rh : RiemannHypothesis)
    (hs : StripGrowth) (hg : HeightGrowth) (hd : SideDecay) : BoundaryInput :=
  kernel_exists.elim fun _ ⟨hp,ha,hm,hr⟩ ↦
    letI := hp
    letI := ha
    boundary_of_growth rh hm hr hs hg hd

/-- Only pointwise zeta growth estimates enter the sufficient implication. -/
theorem criterion_from_growth (ha : Conditions → StripGrowth ∧ HeightGrowth ∧ SideDecay) :
    (Conditions → Tendsto logMean atTop (𝓝 (∑' ρ, ‖coefficient ρ‖ ^ 2))) ∧
    (¬ Conditions → Tendsto logMean atTop atTop) ∧
    (∀ X : ℕ → ℝ, Tendsto X atTop atTop → ∀ C : ℝ,
      (∃ᶠ j in atTop, logMean (X j) ≤ C) →
        Conditions ∧ Tendsto logMean atTop (𝓝 (∑' ρ, ‖coefficient ρ‖ ^ 2))) :=
  criterion_from_edges fun hc ↦ growth_suffices hc.1 (ha hc).1 (ha hc).2.1 (ha hc).2.2

end Kernel

end SquarefreeMean

namespace SquarefreeMean
section Annulus

open Set Metric Bornology Asymptotics


private lemma annulus_estimate {u : ℂ → ℂ} {c : ℂ} {R r ρ A B : ℝ} (n : ℕ)
    (hρ : 0 < ρ) (h₁ : ρ ≤ r) (h₂ : r ≤ R) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hd : DifferentiableOn ℂ u (closedBall c R))
    (h : ∀ z : ℂ, ‖z - c‖ ≤ ρ → ‖u z‖ ≤ A)
    (h' : ∀ z : ℂ, ‖z - c‖ ≤ R → ‖u z‖ ≤ B) {z : ℂ} (hz : ‖z - c‖ ≤ r) :
    ‖u z‖ ≤ A * (r / ρ) ^ n + B * (r / R) ^ n := by
  have hr := hρ.trans_le h₁
  have hR := hr.trans_le h₂
  by_cases hz' : ‖z - c‖ ≤ ρ
  · exact (h z hz').trans ((le_mul_of_one_le_right hA
      (one_le_pow₀ ((one_le_div hρ).mpr h₁))).trans (le_add_of_nonneg_right (by positivity)))
  let S := closedBall c R ∩ (ball c ρ)ᶜ
  let f := fun w ↦ u w / (w - c) ^ n
  have hs : IsClosed S := isClosed_closedBall.inter isOpen_ball.isClosed_compl
  have hS : DifferentiableOn ℂ f (closure S) := by
    rw [hs.closure_eq]
    refine (hd.mono inter_subset_left).div
      ((differentiableOn_id.sub_const c).pow _) fun w hw ↦ pow_ne_zero _ ?_
    exact sub_ne_zero.mpr (fun e ↦ hw.2 (e.symm ▸ mem_ball_self hρ))
  have hb : ∀ w ∈ frontier S, ‖f w‖ ≤ A / ρ ^ n + B / R ^ n := by
    intro w hw
    have hw' := frontier_inter_subset _ _ hw
    rw [frontier_closedBall _ hR.ne',frontier_compl,frontier_ball _ hρ.ne'] at hw'
    rw [show f w = _ from rfl,norm_div,norm_pow]
    rcases hw' with ⟨h₃,_⟩ | ⟨_,h₃⟩
    · rw [mem_sphere, dist_eq_norm] at h₃
      rw [h₃]
      exact (div_le_div_of_nonneg_right (h' _ h₃.le) (by positivity)).trans
        (le_add_of_nonneg_left (by positivity))
    · rw [mem_sphere, dist_eq_norm] at h₃
      rw [h₃]
      exact (div_le_div_of_nonneg_right (h _ h₃.le) (by positivity)).trans
        (le_add_of_nonneg_right (by positivity))
  have hw := Complex.norm_le_of_forall_mem_frontier_norm_le
    (isBounded_closedBall.subset (show S ⊆ closedBall c R from inter_subset_left))
    hS.diffContOnCl hb (z := z) (subset_closure
      ⟨by rw [mem_closedBall,dist_eq_norm]; exact hz.trans h₂,
        by rw [mem_compl_iff,mem_ball,dist_eq_norm]; exact not_lt.mpr (le_of_not_ge hz')⟩)
  unfold f at hw
  rw [norm_div,norm_pow,div_le_iff₀ (pow_pos (hρ.trans (lt_of_not_ge hz')) _)] at hw
  exact hw.trans <| (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (norm_nonneg _) hz _) (by positivity)).trans_eq (by rw [div_pow,div_pow]; ring)

private lemma weaken_log {u : ℂ → ℂ} {c : ℂ} {R r : ℝ} (h : r < R) (hr : 1 / 2 ≤ r)
    (hR : R < 3 / 2) (hd : DifferentiableOn ℂ u (ball c (3 / 2))) (h0 : u c = 0)
    {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hi : ∀ z ∈ ball c (3 / 4), (u z).re ≤ A)
    (ho : ∀ z ∈ ball c (3 / 2), (u z).re ≤ B) (n : ℕ) {z : ℂ} (hz : ‖z - c‖ ≤ r) :
    ‖u z‖ ≤ 4 * A * (r / (1 / 2)) ^ n + (3 / (3 / 2 - R)) * B * (r / R) ^ n := by
  have hp : 0 < 3 / 2 - R := by linarith
  refine annulus_estimate n (by norm_num) hr h.le (by positivity) (by positivity)
    (hd.mono (closedBall_subset_ball hR)) ?_ ?_ hz
  · intro w hw
    have hk := disk_log_upper (R := 3 / 4) (by norm_num) hA
      (hd.mono (ball_subset_ball (by norm_num))) (fun x hx ↦ by
        rw [h0,sub_zero]; exact hi x hx) (z := w) (by linarith)
    rw [h0,sub_zero] at hk
    exact hk.trans <| by rw [div_le_iff₀ (by linarith : 0 < 3 / 4 - ‖w - c‖)]; nlinarith
  · intro w hw
    have hk := disk_log_upper (by norm_num) hB hd (fun x hx ↦ by
      rw [h0,sub_zero]; exact ho x hx) (z := w) (by linarith)
    rw [h0,sub_zero] at hk
    rw [div_mul_eq_mul_div]
    refine hk.trans <| div_le_div₀ (by positivity) ?_ hp (by linarith)
    nlinarith

end Annulus

end SquarefreeMean

namespace SquarefreeMean
section Normalized

open Set Metric Bornology Asymptotics


/-- Zeta with the pole removed and bounded size on the line of
absolute convergence. -/
def normZeta (s : ℂ) : ℂ := s * zetaScale s

private lemma normZeta_eq {s : ℂ} (h0 : s ≠ 0) (h1 : s ≠ 1) :
    normZeta s = (1 - s⁻¹) * riemannZeta s := by
  rw [normZeta,scale_eq h1]
  field_simp

private lemma normZeta_center : ∃ C : ℝ, 1 ≤ C ∧
    ∀ z : ℂ, z.re = 2 → 1 ≤ C * ‖normZeta z‖ := by
  obtain ⟨C,hC,h⟩ := center_lower
  refine ⟨max 1 (2 * C),le_max_left _ _,fun z hz ↦ ?_⟩
  have h0 : z ≠ 0 := fun e ↦ by norm_num [e] at hz
  have h1 : z ≠ 1 := fun e ↦ by norm_num [e] at hz
  have hp : 2 ≤ ‖z‖ := hz.ge.trans (Complex.re_le_norm _)
  have hu : 1 / 2 ≤ ‖1 - z⁻¹‖ := by
    have hi := norm_sub_norm_le (1 : ℂ) z⁻¹
    rw [norm_one,norm_inv] at hi
    linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hp, one_div ‖z‖]
  refine (h z hz).trans ?_
  rw [normZeta_eq h0 h1,norm_mul,← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  exact le_trans (by nlinarith : C ≤ 2 * C * ‖1 - z⁻¹‖)
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

private lemma normZeta_euler : ∃ B : ℝ, 1 ≤ B ∧
    ∀ z : ℂ, 5 / 4 ≤ z.re → ‖normZeta z‖ ≤ B := by
  let b := fun n : ℕ ↦ ‖LSeries.term 1 (5 / 4) n‖
  have hb : Summable b := (show Summable (LSeries.term 1 (5 / 4)) from
    LSeriesSummable_one_iff.mpr (by norm_num)).norm
  refine ⟨max 1 (2 * ∑' n, b n),le_max_left _ _,fun z hz ↦ ?_⟩
  have h0 : z ≠ 0 := fun e ↦ by norm_num [e] at hz
  have h1 : z ≠ 1 := fun e ↦ by norm_num [e] at hz
  have hp : 1 ≤ ‖z‖ := (by linarith : 1 ≤ z.re).trans (Complex.re_le_norm _)
  have hu : ‖1 - z⁻¹‖ ≤ 2 := (norm_sub_le _ _).trans (by
    rw [norm_one,norm_inv]
    linarith [inv_le_one_of_one_le₀ hp])
  have hi : 1 < z.re := by linarith
  have hh : Summable (LSeries.term 1 z) := LSeriesSummable_one_iff.mpr hi
  rw [normZeta_eq h0 h1,norm_mul,← LSeries_one_eq_riemannZeta hi]
  apply le_trans _ (le_max_right _ _)
  refine mul_le_mul hu ((norm_tsum_le_tsum_norm hh.norm).trans
    (hh.norm.tsum_le_tsum ?_ hb)) (norm_nonneg _) (by norm_num)
  intro n
  unfold b
  rw [LSeries.norm_term_eq, LSeries.norm_term_eq]
  split_ifs with hn
  · exact le_rfl
  have h : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  exact div_le_div_of_nonneg_left (norm_nonneg _) (by positivity)
    (Real.rpow_le_rpow_of_exponent_le h (by simpa using hz))

private lemma centered_re {c z : ℂ} (hc : c.re = 2) {R : ℝ} (hz : z ∈ ball c R) :
    2 - R < z.re := by
  have h := Complex.re_le_norm (c - z)
  rw [Complex.sub_re,hc,norm_sub_rev] at h
  rw [mem_ball,dist_eq_norm] at hz
  linarith

private lemma normalized_log_control (rh : RiemannHypothesis) {B C : ℝ} (hC : 1 ≤ C)
    (hc : ∀ w : ℂ, w.re = 2 → 1 ≤ C * ‖normZeta w‖)
    (hb : ∀ w : ℂ, 5 / 4 ≤ w.re → ‖normZeta w‖ ≤ B) {z : ℂ}
    (hz : z.re = 2) :
    ∃ u : ℂ → ℂ, u z = 0 ∧ DifferentiableOn ℂ u (ball z (3 / 2)) ∧
      (∀ w ∈ ball z (3 / 2), normZeta w = normZeta z * Complex.exp (u w)) ∧
      (∀ w ∈ ball z (3 / 4), (u w).re ≤ C * B) ∧
      (∀ w ∈ ball z (3 / 2), (u w).re ≤ Real.log (320 * C) + Real.log (1 + |z.im|)) := by
  have hp : 0 < C := by linarith
  have hd : DifferentiableOn ℂ normZeta (ball z (3 / 2)) := fun w hw ↦
    (differentiableAt_id.mul (zeta_scale_bound.1 w
      (by linarith [centered_re hz hw]))).differentiableWithinAt
  have hn : ∀ w ∈ ball z (3 / 2), normZeta w ≠ 0 := fun w hw ↦ by
    have hr : 1 / 2 < w.re := by linarith [centered_re hz hw]
    exact mul_ne_zero (fun e ↦ by norm_num [e] at hr) (scale_nz rh hr)
  obtain ⟨u,h0,hu,he⟩ := normalized_log (by norm_num) hd hn
  have hh (w : ℂ) (hw : w ∈ ball z (3 / 2)) : Real.exp (u w).re ≤ C * ‖normZeta w‖ := by
    rw [he w hw,norm_mul,Complex.norm_exp,← mul_assoc]
    exact le_mul_of_one_le_left (Real.exp_pos _).le (hc _ hz)
  refine ⟨u,h0,hu,he,fun w hw ↦ ?_,fun w hw ↦ ?_⟩
  · have hi := hh w (ball_subset_ball (by norm_num : (3 / 4 : ℝ) ≤ 3 / 2) hw)
    have hk := mul_le_mul_of_nonneg_left (hb w (by linarith [centered_re hz hw])) hp.le
    linarith [Real.add_one_le_exp (u w).re]
  · rw [← Real.log_mul (by positivity) (by positivity),
      Real.le_log_iff_exp_le (by positivity)]
    have hk : ‖w‖ ≤ 4 * (1 + |z.im|) := by
      have hi := Complex.norm_le_abs_re_add_abs_im z
      rw [hz, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hi
      have hj := norm_sub_norm_le w z
      rw [mem_ball,dist_eq_norm] at hw
      linarith [abs_nonneg z.im]
    have ht := scale_bound (s := w) (by linarith [centered_re hz hw])
    refine (hh _ hw).trans ?_
    rw [normZeta,norm_mul]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul hk ht (norm_nonneg _) (by positivity))
      hp.le).trans_eq (by ring)

end Normalized

end SquarefreeMean

namespace SquarefreeMean
section Subpower

open Set Metric Bornology Asymptotics


private lemma log_decay {r : ℝ} (hr : 1 / 2 ≤ r) (hr' : r < 3 / 2)
    {A B ε : ℝ} (hA : 0 < A) (hB : 0 < B) (hε : 0 < ε) :
    ∃ D : ℝ, ∀ (u : ℂ → ℂ) (c : ℂ), u c = 0 → DifferentiableOn ℂ u (ball c (3 / 2)) →
      (∀ z ∈ ball c (3 / 4), (u z).re ≤ A) →
      (∀ z ∈ ball c (3 / 2), (u z).re ≤ B + Real.log (1 + |c.im|)) →
      ∀ z : ℂ, ‖z - c‖ ≤ r → ‖u z‖ ≤ D + ε * Real.log (1 + |c.im|) := by
  obtain ⟨R,h,hR⟩ := exists_between hr'
  have hp : 0 < R := by linarith
  have ht : Tendsto (fun n : ℕ ↦ 3 / (3 / 2 - R) * (r / R) ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (div_nonneg (by linarith : 0 ≤ r) hp.le) ((div_lt_one hp).mpr h)).const_mul (3 / (3 / 2 - R))
  obtain ⟨n,hn⟩ := (ht.eventually (gt_mem_nhds hε)).exists
  refine ⟨4 * A * (r / (1 / 2)) ^ n + ε * B, fun u c h0 hd hi ho z hz ↦ ?_⟩
  have hu := add_pos_of_pos_of_nonneg hB
    (Real.log_nonneg (show 1 ≤ 1 + |c.im| from le_add_of_nonneg_right (abs_nonneg _)))
  have hh := mul_le_mul_of_nonneg_right (le_of_lt hn) hu.le
  exact (weaken_log h hr hR hd h0 hA hu hi ho n hz).trans (by linarith)

private lemma center_estimate {z : ℂ} {d : ℝ} (hz : z.re ∈ Icc (1 / 2 + d) (5 / 2)) :
    ‖z - discCenter z.im‖ ≤ max (1 / 2) (3 / 2 - d) := by
  have he : z - discCenter z.im = ↑(z.re - 2) := by
    apply Complex.ext <;> simp [discCenter]
  rw [he, Complex.norm_real, Real.norm_eq_abs, abs_le]
  constructor
  · linarith [hz.1,le_max_right (1 / 2 : ℝ) (3 / 2 - d)]
  · linarith [hz.2,le_max_left (1 / 2 : ℝ) (3 / 2 - d)]

private lemma exp_of_small_log {w : ℂ} {D ε H : ℝ} (hH : 0 < H) (h : ‖w‖ ≤ D + ε * Real.log H) :
    Real.exp w.re ≤ Real.exp D * H ^ ε ∧ Real.exp (-w.re) ≤ Real.exp D * H ^ ε := by
  rw [Real.rpow_def_of_pos hH, ← Real.exp_add, Real.exp_le_exp, Real.exp_le_exp,
    mul_comm (Real.log H)]
  exact ⟨(Complex.re_le_norm _).trans h,((neg_le_abs _).trans
    (Complex.abs_re_le_norm _)).trans h⟩

/-- Uniform subpower growth of the normalized zeta function and its
reciprocal on every closed substrip to the right of the critical line. -/
theorem subpower (rh : RiemannHypothesis) {d ε : ℝ} (hd : 0 < d) (hε : 0 < ε) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ z : ℂ, z.re ∈ Icc (1 / 2 + d) (5 / 2) →
      ‖normZeta z‖ ≤ K * (1 + |z.im|) ^ ε ∧ 1 ≤ K * (1 + |z.im|) ^ ε * ‖normZeta z‖ := by
  obtain ⟨C,hC,hc⟩ := normZeta_center
  obtain ⟨B,hB,hb⟩ := normZeta_euler
  have hp := zero_lt_one.trans_le hC
  have hq := zero_lt_one.trans_le hB
  let r := max (1 / 2 : ℝ) (3 / 2 - d)
  have hr : r < 3 / 2 := max_lt (by norm_num) (by linarith)
  obtain ⟨D,hD⟩ := log_decay (le_max_left _ _) hr (mul_pos hp hq)
    (Real.log_pos (by linarith : 1 < 320 * C)) hε
  refine ⟨max 1 (max B C * Real.exp D),le_max_left _ _,fun z hz ↦ ?_⟩
  let c := discCenter z.im
  have hcc := center_re z.im
  obtain ⟨u,h0,hu,he,hi,ho⟩ := normalized_log_control rh hC hc hb hcc
  have hh := hD u c h0 hu hi ho z (center_estimate hz)
  have him : c.im = z.im := by simp [c,discCenter]
  rw [him] at hh
  obtain ⟨h₁,h₂⟩ := exp_of_small_log (by positivity) hh
  have hw : z ∈ ball c (3 / 2) := by
    rw [mem_ball,dist_eq_norm]
    exact (center_estimate hz).trans_lt hr
  have hK : max B C * (Real.exp D * (1 + |z.im|) ^ ε) ≤
      max 1 (max B C * Real.exp D) * (1 + |z.im|) ^ ε := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  rw [he _ hw,norm_mul,Complex.norm_exp]
  refine ⟨(mul_le_mul ((hb c (by linarith)).trans (le_max_left _ _))
    h₁ (Real.exp_pos _).le (by positivity)).trans hK, ?_⟩
  have hv := (mul_le_mul (le_max_right B C) h₂ (Real.exp_pos _).le (by positivity)).trans hK
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hv (by positivity))
  rw [mul_mul_mul_comm,Real.exp_neg,inv_mul_cancel₀ (Real.exp_pos _).ne',mul_one]
  exact hc c hcc

end Subpower

end SquarefreeMean

namespace SquarefreeMean
section StripPolynomial

open Set Metric Bornology Asymptotics


private lemma bounded_square_numerator :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z : ℂ, 1 / 8 ≤ z.re → ‖dslope regularNum 1 z * z‖ ≤ M := by
  have hop : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hd : DifferentiableOn ℂ regularNum {z : ℂ | 0 < z.re} :=
    fun z hz ↦ (regular_diff_pair _ hz).2.differentiableWithinAt
  have hp := (Complex.differentiableOn_dslope
    (c := 1) (hop.mem_nhds (by change 0 < (1 : ℂ).re; simp))).mpr hd
  have hi : closedBall (1 : ℂ) (1 / 2) ⊆ {z : ℂ | 0 < z.re} := fun z hz ↦ by
    have h := Complex.re_le_norm (1 - z)
    rw [Complex.sub_re,Complex.one_re,norm_sub_rev] at h
    rw [mem_closedBall,dist_eq_norm] at hz
    change 0 < z.re
    linarith
  obtain ⟨M,hM⟩ := (isCompact_closedBall (1 : ℂ) (1 / 2)).exists_bound_of_continuousOn
    ((hp.mono hi).continuousOn.mul continuousOn_id)
  let C := 6400 + 2560 * ‖(riemannZeta 2)⁻¹‖
  refine ⟨max M (C * 3), le_max_of_le_right (by unfold C; positivity), fun z hz ↦ ?_⟩
  by_cases h : z ∈ closedBall (1 : ℂ) (1 / 2)
  · exact (hM z h).trans (le_max_left _ _)
  rw [mem_closedBall,dist_eq_norm, not_le] at h
  have ht : 0 < ‖z - 1‖ := by linarith
  have h₁ : z ≠ 1 := sub_ne_zero.mp (norm_pos_iff.mp ht)
  have h₂ : ‖z‖ ≤ 3 * ‖z - 1‖ := by
    have h₃ := norm_sub_norm_le z 1
    rw [norm_one] at h₃
    linarith
  rw [dslope_of_ne _ h₁,slope_def_field,regularNum_one,sub_zero,norm_mul,norm_div,
    div_mul_eq_mul_div]
  refine le_trans ?_ (le_max_right _ _)
  rw [div_le_iff₀ ht,mul_assoc]
  exact mul_le_mul (regular_pair_bound z hz).2 h₂ (norm_nonneg _) (by unfold C; positivity)

private lemma spectral_im (z : ℂ) : (spectralPoint z).im = 2 * Real.pi * z.im := by
  simp [spectralPoint]

private lemma twice_im (z : ℂ) : |(2 * spectralPoint z).im| = 4 * Real.pi * |z.im| := by
  simp [spectral_im,abs_mul,abs_of_pos Real.pi_pos]
  ring

private lemma upper_arg {z : ℂ} (hz : z.re ∈ Icc leftLine rightLine) :
    (spectralPoint z).re ∈ Icc (1 / 8) (5 / 4) := by
  have ha := (div_le_iff₀ (by positivity : 0 < 2 * Real.pi)).mp hz.1
  have hb := (le_div_iff₀ (by positivity : 0 < 2 * Real.pi)).mp hz.2
  rw [spectral_re]
  constructor <;> linarith

private lemma zeta_of_lower {M D : ℝ} (hM : 0 ≤ M) (hD : 0 ≤ D)
    {s : ℂ} (h : ‖dslope regularNum 1 s * s‖ ≤ M)
    (hi : 1 ≤ D * ‖zetaScale (2 * s)‖) : ‖analyticSquare s‖ ≤ M * D := by
  have hp := pos_of_mul_pos_right (zero_lt_one.trans_le hi) hD
  rw [analyticSquare,norm_div,norm_mul (4 : ℂ),Complex.norm_ofNat,
    div_le_iff₀ (by positivity)]
  refine h.trans ?_
  rw [mul_assoc]
  exact le_mul_of_one_le_right hM (by linarith)

private lemma strip_height (z : ℂ) (hz : z.re ∈ Icc leftLine rightLine) :
    ‖2 * spectralPoint z‖ ≤ (4 + 4 * Real.pi) * (1 + |z.im|) := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [twice_im]
  have h := upper_arg hz
  have hh : |(2 * spectralPoint z).re| ≤ 5 / 2 := by
    rw [abs_le]
    simp
    constructor <;> linarith [h.1,h.2]
  linarith [abs_nonneg z.im,Real.pi_pos]

/-- Polynomial growth on positive strips follows from RH alone. -/
theorem positive_strip_growth (rh : RiemannHypothesis) : StripGrowth := by
  intro a ha
  obtain ⟨M,hM,hm⟩ := bounded_square_numerator
  obtain ⟨K,hK,hk⟩ := subpower rh (mul_pos (by positivity : 0 < 4 * Real.pi) ha.1)
    (by norm_num : (0 : ℝ) < 1)
  have hp := zero_lt_one.trans_le hK
  refine ⟨2,M * (K * (4 + 4 * Real.pi) ^ 2),by positivity,fun z hz ↦ ?_⟩
  have hi : z.re ∈ Icc leftLine rightLine := ⟨(left_neg.trans ha.1).le.trans hz.1,hz.2⟩
  have hu := upper_arg hi
  have hs : (2 * spectralPoint z).re ∈ Icc (1 / 2 + 4 * Real.pi * a) (5 / 2) := by
    have h := mul_le_mul_of_nonneg_left hz.1 (by positivity : 0 ≤ Real.pi)
    rw [spectral_re] at hu
    simp only [mem_Icc,Complex.mul_re,spectral_re]
    norm_num
    constructor <;> linarith [hu.2]
  have hf := (hk _ hs).2
  rw [Real.rpow_one,twice_im,normZeta,norm_mul,← mul_assoc] at hf
  have hb : 1 + 4 * Real.pi * |z.im| ≤ (4 + 4 * Real.pi) * (1 + |z.im|) := by
    linarith [Real.pi_pos,abs_nonneg z.im]
  have hj := mul_le_mul (mul_le_mul_of_nonneg_left hb hp.le) (strip_height z hi)
    (norm_nonneg _) (by positivity)
  exact (zeta_of_lower hM (by positivity) (hm _ hu.1)
    (hf.trans (mul_le_mul_of_nonneg_right hj (norm_nonneg _)))).trans_eq (by ring)

end StripPolynomial

end SquarefreeMean

namespace SquarefreeMean
section HeightLoss

open Set Metric Bornology Asymptotics


private def logLoss (x : ℝ) : ℝ := (Icc (-1 : ℝ) 1).indicator (fun u ↦ |Real.log u|) x

private lemma loss_nonneg (x : ℝ) : 0 ≤ logLoss x := by
  unfold logLoss
  rw [indicator]
  split_ifs <;> positivity

private lemma loss_integrable : Integrable logLoss :=
  (integrable_indicator_iff measurableSet_Icc).mpr ((intervalIntegrable_iff_integrableOn_Icc_of_le
    (by norm_num : (-1 : ℝ) ≤ 1) (by finiteness)).mp intervalIntegral.intervalIntegrable_log'.abs)

private lemma loss_bound {x : ℝ} (hx : x ≠ 0) : 1 ≤ Real.exp (logLoss x) * |x| := by
  by_cases h : x ∈ Icc (-1 : ℝ) 1
  · rw [logLoss,indicator_of_mem h]
    have hp := abs_pos.mpr hx
    calc
      1 = Real.exp (-Real.log |x|) * |x| := by
        rw [Real.exp_neg,Real.exp_log hp,inv_mul_cancel₀ hp.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by
        rw [Real.log_abs]; exact neg_le_abs _)) hp.le
  · rw [logLoss,indicator_of_notMem h,Real.exp_zero,one_mul]
    exact le_of_not_ge (fun hh ↦ h (abs_le.mp hh))

private def score (B : Finset ℂ) (y : ℝ) : ℝ := ∑ a ∈ B, logLoss (y - a.im)

private lemma score_nonneg (B : Finset ℂ) (y : ℝ) : 0 ≤ score B y :=
  Finset.sum_nonneg fun _ _ ↦ loss_nonneg _

private lemma score_integral (B : Finset ℂ) :
    Integrable (score B) ∧ (∫ y, score B y) = B.card * ∫ x, logLoss x := by
  have h (a : ℂ) (_ : a ∈ B) : Integrable (fun y ↦ logLoss (y - a.im)) :=
    loss_integrable.comp_sub_right _
  refine ⟨integrable_finsetSum B h, ?_⟩
  simp only [score,integral_finsetSum B h,integral_sub_right_eq_self,Finset.sum_const,nsmul_eq_mul]

private lemma select_height (B D : Finset ℂ) (V : ℝ) :
    ∃ y ∈ Ioc V (V + 1 / 32), (∀ a ∈ B, y ≠ a.im) ∧ (∀ a ∈ D, -y ≠ a.im) ∧
      score B y + score D (-y) ≤
        32 * (((B.card : ℝ) + D.card) * (∫ x, logLoss x) + 1) := by
  let f (y : ℝ) := score B y + score D (-y)
  let S := Ioc V (V + 1 / 32)
  let L := ((B.card : ℝ) + D.card) * ∫ x, logLoss x
  obtain ⟨hb,hb'⟩ := score_integral B
  obtain ⟨hd,hd'⟩ := score_integral D
  have hi : Integrable f := hb.add hd.comp_neg
  have hu : (∫ y in S, f y) ≤ L := by
    refine (setIntegral_le_integral hi (Eventually.of_forall fun _ ↦
      add_nonneg (score_nonneg _ _) (score_nonneg _ _))).trans_eq ?_
    unfold f L
    rw [integral_add hb hd.comp_neg, integral_neg_eq_self,hb',hd',add_mul]
  have hB : ∀ᵐ y ∂volume.restrict S, ∀ a ∈ B, y ≠ a.im :=
    (eventually_all_finset B).mpr fun a _ ↦ (countable_singleton a.im).ae_notMem _
  have hD : ∀ᵐ y ∂volume.restrict S, ∀ a ∈ D, -y ≠ a.im :=
    (eventually_all_finset D).mpr fun a _ ↦
      ((countable_singleton a.im).preimage neg_injective).ae_notMem _
  by_contra hn
  have hv : ∀ᵐ y ∂volume.restrict S, 32 * (L + 1) ≤ f y := by
    filter_upwards [ae_restrict_mem (show MeasurableSet S from measurableSet_Ioc),hB,hD]
      with y hy hy' hy''
    exact le_of_not_ge fun he ↦ hn ⟨y,hy,hy',hy'',he⟩
  have ht := (integral_mono_ae (integrable_const _) hi.integrableOn hv).trans hu
  rw [setIntegral_const,measureReal_def,Real.volume_Ioc,add_sub_cancel_left,ENNReal.toReal_ofReal
    (by norm_num : (0 : ℝ) ≤ 1 / 32), smul_eq_mul] at ht
  linarith

private lemma product_lower (B : Finset ℂ) (z : ℂ) (hn : ∀ a ∈ B, z.im ≠ a.im) :
    1 ≤ Real.exp (B.card * Real.log 4 + score B z.im) * ‖localProduct B z‖ := by
  rw [localProduct,norm_prod,Real.exp_add,Real.exp_nat_mul,Real.exp_log (by norm_num : (0 : ℝ) < 4),
    score,Real.exp_sum,← Finset.prod_const (s := B),← Finset.prod_mul_distrib,
    ← Finset.prod_mul_distrib]
  refine Finset.one_le_prod₀ ?_
  intro a ha
  rw [norm_div,Complex.norm_ofNat]
  have h := Complex.abs_im_le_norm (z - a)
  rw [Complex.sub_im] at h
  exact (loss_bound (sub_ne_zero.mpr (hn a ha))).trans <|
    (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le).trans_eq (by ring)

end HeightLoss

end SquarefreeMean

namespace SquarefreeMean
section LocalLower

open Set Metric Bornology Asymptotics


private lemma disk_lower {u : ℂ → ℂ} {c : ℂ} {M : ℝ} (hM : 0 < M)
    (hd : DifferentiableOn ℂ u (ball c (15 / 8))) (hn : ∀ w ∈ ball c (15 / 8), u w ≠ 0)
    (hb : ∀ w ∈ ball c (15 / 8), ‖u w‖ ≤ ‖u c‖ * Real.exp M)
    {z : ℂ} (hz : ‖z - c‖ ≤ 29 / 16) : ‖u c‖ ≤ Real.exp (58 * M) * ‖u z‖ := by
  obtain ⟨v,h0,hv,he⟩ := normalized_log (by norm_num) hd hn
  have hp := norm_pos_iff.mpr (hn _ (mem_ball_self (by norm_num)))
  have hh (w : ℂ) (hw : w ∈ ball c (15 / 8)) : (v w - v c).re ≤ M := by
    have h := hb w hw
    rw [he w hw,norm_mul,Complex.norm_exp] at h
    rw [h0,sub_zero]
    exact Real.exp_le_exp.mp (le_of_mul_le_mul_left h hp)
  have h := disk_log_upper (by norm_num) hM hv hh (z := z) (by linarith)
  rw [h0,sub_zero] at h
  have hu : ‖v z‖ ≤ 58 * M :=
    h.trans (by rw [div_le_iff₀ (by linarith : 0 < 15 / 8 - ‖z - c‖)]; nlinarith)
  rw [he z (by rw [mem_ball,dist_eq_norm]; linarith),norm_mul,Complex.norm_exp,
    mul_left_comm,← Real.exp_add]
  exact le_mul_of_one_le_right hp.le (Real.one_le_exp_iff.mpr
    (by linarith [neg_le_abs (v z).re,Complex.abs_re_le_norm (v z)]))

private lemma factorization_size {c : ℂ} {B : Finset ℂ} {g : ℂ → ℂ}
    (hB : ∀ a ∈ B, a.re = 1 / 2 ∧ ‖c - a‖ ≤ 2 ∧ zetaScale a = 0)
    (he : zetaScale c = localProduct B c * g c) :
    2 ^ B.card * ‖zetaScale c‖ ≤ ‖g c‖ := by
  have h : 2 ^ B.card * ‖localProduct B c‖ ≤ 1 := by
    rw [localProduct,norm_prod,← Finset.prod_const (s := B),← Finset.prod_mul_distrib]
    have hi := Finset.prod_le_prod₀ (s := B)
      (f := fun a ↦ 2 * ‖(c - a) / 4‖) (g := fun _ ↦ (1 : ℝ))
      (fun _ _ ↦ by positivity) (fun a ha ↦ by
        rw [norm_div,Complex.norm_ofNat]; linarith [(hB a ha).2.1])
    simpa only [Finset.prod_const_one] using hi
  rw [he,norm_mul,← mul_assoc]
  exact mul_le_of_le_one_left (norm_nonneg _) h

private lemma local_profile (rh : RiemannHypothesis) (hs : SimpleZeros) {C H : ℝ} (hC : 0 < C)
    (hl : ∀ z : ℂ, z.re = 2 → 1 ≤ C * ‖riemannZeta z‖)
    {c : ℂ} (hc : c.re = 2) (hH : 2 ≤ H) (ht : ‖c‖ ≤ H) :
    let M := logConstant C * Real.log H
    ∃ B : Finset ℂ, (B.card : ℝ) ≤ M / Real.log 2 ∧
      ∀ z : ℂ, ‖z - c‖ ≤ 29 / 16 → (∀ a ∈ B, z.im ≠ a.im) →
        1 ≤ Real.exp (59 * M + B.card * Real.log 4 + score B z.im) * ‖zetaScale z‖ := by
  let M := logConstant C * Real.log H
  have hp : 0 < H := by linarith
  have hM : 0 < M := mul_pos (logConstant_pos _) (Real.log_pos (by linarith))
  obtain ⟨B,hB,hz⟩ := local_zeros hc rh
  obtain ⟨g,hg,hg₁,hg₂,he⟩ := local_factorization B hc zeta_scale_bound hB
  have hv := removed_nonzero hs hc hz hg he
  have hb := local_ratio_bound hC hl hH hc ht hg₁ hg₂
  have h₀ : c ∈ ball c (15 / 8) := mem_ball_self (by norm_num)
  have hh : 1 ≤ C * H ^ 2 * ‖zetaScale c‖ :=
    (scale_center_lower hC hl hc).trans <| mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ht 2) hC.le) (norm_nonneg _)
  have h₁ := factorization_size hB (he c h₀)
  have h₂ : 2 ^ B.card ≤ Real.exp M := by
    have hu : 1 ≤ (C * H ^ 2 * ‖zetaScale c‖) ^ 25 := one_le_pow₀ hh
    refine (le_mul_of_one_le_right (by positivity : (0 : ℝ) ≤ 2 ^ B.card) hu).trans ?_
    have hl' := (mul_le_mul_of_nonneg_right h₁
      (by positivity : 0 ≤ ‖zetaScale c‖ ^ 24)).trans (hg₂ c h₀)
    refine le_trans ?_ (logConstant_bound hC hH)
    exact (by
      rw [mul_pow _ (C * H ^ 2)]
      convert (mul_le_mul_of_nonneg_right hl' (by positivity : 0 ≤ (C * H ^ 2) ^ 25)) using 1
      ring)
  refine ⟨B,?_,fun z hdist hn ↦ ?_⟩
  · rw [le_div_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))]
    exact Real.exp_le_exp.mp (by rw [Real.exp_nat_mul,Real.exp_log (by norm_num : (0 : ℝ) < 2)]
                                 exact h₂)
  have he' : C * H ^ 2 ≤ Real.exp M := by
    have h₃ := (scale_bound (s := c) (by linarith))
    have h₄ : 1 ≤ 80 * (C * H ^ 2) := by
      rw [mul_comm]
      exact hh.trans (mul_le_mul_of_nonneg_left h₃ (by positivity))
    exact (show C * H ^ 2 ≤ 80 * (C * H ^ 2) by nlinarith [show 0 ≤ C * H ^ 2 by positivity]).trans
      ((le_self_pow₀ h₄ (by norm_num : (25 : ℕ) ≠ 0)).trans (logConstant_bound hC hH))
  have h₅ := hh.trans (mul_le_mul he' (hg₁.trans (disk_lower hM hg hv hb hdist))
    (norm_nonneg _) (Real.exp_pos _).le)
  have h₆ := one_le_mul_of_one_le_of_one_le h₅ (product_lower B z hn)
  change 1 ≤ Real.exp (59 * M + B.card * Real.log 4 + score B z.im) * ‖zetaScale z‖
  rw [he z (by rw [mem_ball,dist_eq_norm]; linarith),norm_mul,add_assoc,Real.exp_add,
    show 59 * M = M + 58 * M by ring,Real.exp_add]
  exact h₆.trans_eq (by ring)

end LocalLower

end SquarefreeMean

namespace SquarefreeMean
section HeightChoice

open Set Metric Bornology Asymptotics


private def heightConstant (C : ℝ) : ℝ :=
  logConstant C * (59 + Real.log 4 / Real.log 2 + 64 * (∫ x, logLoss x) / Real.log 2)

private lemma loss_integral_nn : 0 ≤ ∫ x, logLoss x := integral_nonneg loss_nonneg

private lemma height_cost (C V : ℝ) (u v s : ℝ)
    (hu : u ≤ logConstant C * Real.log (2 + V) / Real.log 2)
    (hv : v ≤ logConstant C * Real.log (2 + V) / Real.log 2)
    (hs : s ≤ 32 * ((u + v) * (∫ x, logLoss x) + 1)) :
    59 * (logConstant C * Real.log (2 + V)) + u * Real.log 4 + s ≤
      heightConstant C * Real.log (2 + V) + 32 := by
  have h := mul_le_mul_of_nonneg_right hu
    (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4))
  have h' := mul_le_mul_of_nonneg_right (add_le_add hu hv) loss_integral_nn
  unfold heightConstant
  simp only [div_eq_mul_inv] at h h' ⊢
  linarith

private lemma heights_near {z : ℂ} (hz : z.re ∈ Icc (1 / 4) (5 / 2)) {v : ℝ}
    (hi : |z.im - v| ≤ 1 / 32) : ‖z - discCenter v‖ ≤ 29 / 16 := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  have h : |z.re - 2| ≤ 7 / 4 := by rw [abs_le]; constructor <;> linarith [hz.1,hz.2]
  simp only [Complex.sub_re,center_re,Complex.sub_im, show (discCenter v).im = v by
    simp [discCenter]]
  linarith

private lemma height_choice (rh : RiemannHypothesis) (hs : SimpleZeros) {C : ℝ} (hC : 0 < C)
    (hl : ∀ z : ℂ, z.re = 2 → 1 ≤ C * ‖riemannZeta z‖) (V : ℝ) (hV : 0 < V) :
    ∃ y ∈ Ioc V (V + 1 / 32), ∀ z : ℂ, z.re ∈ Icc (1 / 4) (5 / 2) → |z.im| = y →
      1 ≤ Real.exp (heightConstant C * Real.log (2 + V) + 32) * ‖zetaScale z‖ := by
  have hH : 2 ≤ 2 + V := by linarith
  have hu (v : ℝ) (hv : |v| = V) : ‖discCenter v‖ ≤ 2 + V := by
    unfold discCenter
    refine (norm_add_le _ _).trans ?_
    simp [hv]
  obtain ⟨B,hB,h₁⟩ := local_profile rh hs hC hl (center_re V) hH (hu _ (abs_of_pos hV))
  obtain ⟨D,hD,h₂⟩ := local_profile rh hs hC hl (center_re (-V)) hH
    (hu _ (by rw [abs_neg, abs_of_pos hV]))
  obtain ⟨y,hy,hb,hd,h⟩ := select_height B D V
  refine ⟨y,hy,fun z hz he ↦ ?_⟩
  rcases (abs_eq (hV.trans hy.1).le).mp he with h₃ | h₃
  · have hi := heights_near hz (v := V) (by rw [h₃,abs_le]; constructor <;> linarith [hy.1,hy.2])
    have hj := h₁ z hi (by rw [h₃]; exact hb)
    rw [h₃] at hj
    exact hj.trans <| mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
      (height_cost C V _ _ _ hB hD ((le_add_of_nonneg_right (score_nonneg D (-y))).trans h)))
      (norm_nonneg _)
  · have hi := heights_near hz (v := -V) (by rw [h₃,abs_le]; constructor <;> linarith [hy.1,hy.2])
    have hj := h₂ z hi (by rw [h₃]; exact hd)
    rw [h₃] at hj
    refine hj.trans <| mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
      (height_cost C V _ _ _ hD hB ?_)) (norm_nonneg _)
    rw [add_comm (D.card : ℝ)]
    exact (le_add_of_nonneg_left (score_nonneg B y)).trans h

private lemma height_polynomial (K : ℝ) :
    ∃ n : ℕ, ∃ D : ℝ, 0 ≤ D ∧ ∀ V : ℝ, 0 < V → ∀ z : ℂ, V ≤ 4 * Real.pi * |z.im| →
      Real.exp (K * Real.log (2 + V) + 32) ≤ D * (1 + |z.im|) ^ n := by
  obtain ⟨n,hn⟩ := exists_nat_gt K
  refine ⟨n,(2 + 4 * Real.pi) ^ n * Real.exp 32,by positivity,fun V hV z hz ↦ ?_⟩
  have h : 2 + V ≤ (2 + 4 * Real.pi) * (1 + |z.im|) := by
    linarith [Real.pi_pos,abs_nonneg z.im]
  have hu := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hn.le
    (Real.log_nonneg (by linarith : 1 ≤ 2 + V)))
  rw [Real.exp_nat_mul,Real.exp_log (by positivity)] at hu
  rw [Real.exp_add,mul_right_comm _ (Real.exp 32),← mul_pow]
  exact mul_le_mul_of_nonneg_right (hu.trans (pow_le_pow_left₀ (by positivity) h _))
    (Real.exp_pos _).le

end HeightChoice

end SquarefreeMean

namespace SquarefreeMean
section Heights

open Set Metric Bornology Asymptotics


private lemma pole_vanish (ρ : ZeroZeta) : zetaScale (2 * spectralPoint (spectralPole ρ)) = 0 := by
  rw [pole_image,mul_div_cancel₀ _ two_ne_zero,scale_eq ρ.property.2.2,ρ.property.1,
    mul_zero,zero_div]

/-- Common heights for the upper and lower edges are obtained by
averaging the logarithmic costs of two finite sets of zeros. -/
theorem selected_heights (rh : RiemannHypothesis) (hs : SimpleZeros) : HeightGrowth := by
  obtain ⟨C,hC,hl⟩ := center_lower
  obtain ⟨n,D,hD,hd⟩ := height_polynomial (heightConstant C)
  obtain ⟨M,hM,hm⟩ := bounded_square_numerator
  choose y hy he using fun k : ℕ ↦ height_choice rh hs hC hl (k + 1) (by positivity)
  have hp : 0 < 4 * Real.pi := by positivity
  have ht : Tendsto y atTop atTop := tendsto_atTop_mono
    (fun k : ℕ ↦ (show (k : ℝ) ≤ y k from (le_add_of_nonneg_right zero_le_one).trans
      (hy k).1.le)) tendsto_natCast_atTop_atTop
  refine ⟨n,M * D,mul_nonneg hM hD,fun k ↦ y k / (4 * Real.pi),ht.atTop_div_const hp,fun k ↦ ?_⟩
  have hu (z : ℂ) (hz : z.re ∈ Icc leftLine rightLine)
      (hi : |z.im| = y k / (4 * Real.pi)) :
      1 ≤ D * (1 + |z.im|) ^ n * ‖zetaScale (2 * spectralPoint z)‖ := by
    have him : |(2 * spectralPoint z).im| = y k := by
      rw [twice_im,hi,mul_div_cancel₀ _ hp.ne']
    have hr : (2 * spectralPoint z).re ∈ Icc (1 / 4) (5 / 2) := by
      have h := upper_arg hz
      simp only [mem_Icc,Complex.mul_re]
      norm_num
      constructor <;> linarith [h.1,h.2]
    exact (he k _ hr him).trans (mul_le_mul_of_nonneg_right
      (hd (k + 1) (by positivity) z (by rw [← twice_im,him]; exact (hy k).1.le)) (norm_nonneg _))
  refine ⟨div_pos ((by positivity : 0 < (k : ℝ) + 1).trans (hy k).1) hp,
    fun ρ hρ ↦ ?_,fun z hz hi ↦ ?_⟩
  · have hi := hu (spectralPole ρ) (by rw [pole_re rh]; exact ⟨left_neg.le,right_pos.le⟩) hρ
    rw [pole_vanish,norm_zero,mul_zero] at hi
    exact not_le.mpr zero_lt_one hi
  · exact (zeta_of_lower hM (by positivity) (hm _ (upper_arg hz).1) (hu _ hz hi)).trans_eq
      (by rw [mul_assoc])

private lemma boundary_from_side (hc : Conditions) (ha : SideDecay) : BoundaryInput :=
  growth_suffices hc.1 (positive_strip_growth hc.1) (selected_heights hc.1 hc.2.1) ha

/-- All the contour operations and kernel estimates in the finite
direction follow from the single side bound. -/
theorem criterion_from_side (ha : Conditions → SideDecay) :
    (Conditions → Tendsto logMean atTop (𝓝 (∑' ρ, ‖coefficient ρ‖ ^ 2))) ∧
    (¬ Conditions → Tendsto logMean atTop atTop) ∧
    (∀ X : ℕ → ℝ, Tendsto X atTop atTop → ∀ C : ℝ,
      (∃ᶠ j in atTop, logMean (X j) ≤ C) →
        Conditions ∧ Tendsto logMean atTop (𝓝 (∑' ρ, ‖coefficient ρ‖ ^ 2))) :=
  criterion_from_edges fun hc ↦ boundary_from_side hc (ha hc)

end Heights

end SquarefreeMean

namespace SquarefreeMean
section GammaConcave

open Set Metric Bornology Asymptotics


private def gammaFactor (t x : ℝ) : ℝ := Real.log x - (1 / 2) * Real.log (x ^ 2 + t ^ 2)

private def xy (x t : ℝ) : ℂ := x + t * Complex.I

private lemma xy_re (x t : ℝ) : (xy x t).re = x := by simp [xy]

private lemma xy_im (x t : ℝ) : (xy x t).im = t := by simp [xy]

private lemma xy_norm_pos {x : ℝ} (hx : 0 < x) (t : ℝ) : 0 < ‖xy x t‖ :=
  hx.trans_le (by simpa only [xy_re] using Complex.re_le_norm (xy x t))

private lemma gammaFactor_eq (t x : ℝ) :
    gammaFactor t x = Real.log x - Real.log ‖xy x t‖ := by
  have h : ‖xy x t‖ ^ 2 = x ^ 2 + t ^ 2 := by
    rw [Complex.sq_norm,Complex.normSq_apply,xy_re,xy_im,sq,sq]
  rw [gammaFactor,← h,Real.log_pow]
  push_cast
  ring

private lemma gammaFactor_deriv (t : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (gammaFactor t) (t ^ 2 / (x * (x ^ 2 + t ^ 2))) x := by
  have h₁ := (hasDerivAt_id' x).log hx.ne'
  have h₂ := (((hasDerivAt_id' x).pow 2).add_const (t ^ 2)).log
    (by exact (by positivity : x ^ 2 + t ^ 2 ≠ 0))
  convert h₁.sub (h₂.const_mul (1 / 2 : ℝ)) using 1
  · rfl
  norm_num
  field_simp
  ring

private lemma gammaFactor_concave (t : ℝ) : ConcaveOn ℝ (Ioi 0) (gammaFactor t) := by
  have hd : DifferentiableOn ℝ (gammaFactor t) (Ioi 0) := fun _ hx ↦
    (gammaFactor_deriv t hx).differentiableAt.differentiableWithinAt
  refine AntitoneOn.concaveOn_of_deriv (convex_Ioi _) hd.continuousOn
    (hd.mono interior_subset) ?_
  rw [isOpen_Ioi.interior_eq]
  intro x hx y hy h
  change 0 < x at hx
  change 0 < y at hy
  rw [(gammaFactor_deriv t hx).deriv,(gammaFactor_deriv t hy).deriv]
  exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
    (mul_le_mul h (by nlinarith) (by positivity) hy.le)

private def gammaLog (t x : ℝ) : ℝ := Real.log ‖(xy x t).Gamma‖ - Real.log ‖Complex.Gamma x‖

private lemma seq_entry {z : ℂ} (hz : 0 < z.re) {n : ℕ} (hn : 0 < n) :
    Real.log ‖Complex.GammaSeq z n‖ =
      Real.log ((n : ℝ) ^ z.re * n.factorial) -
        ∑ j ∈ Finset.range (n + 1), Real.log ‖z + j‖ := by
  have hp (j : ℕ) (_ : j ∈ Finset.range (n + 1)) : ‖z + j‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (fun h ↦ by
      have hh := congrArg Complex.re h
      simp only [Complex.add_re,Complex.natCast_re,Complex.zero_re] at hh
      linarith [Nat.cast_nonneg (α := ℝ) j])
  rw [Complex.GammaSeq,norm_div,norm_mul,Complex.norm_natCast_cpow_of_pos hn,Complex.norm_natCast,
    norm_prod,Real.log_div (by positivity) (Finset.prod_ne_zero_iff.mpr hp),Real.log_prod hp]

private lemma gammaLog_limit (t : ℝ) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n ↦ ∑ j ∈ Finset.range (n + 1), gammaFactor t (x + j))
      atTop (𝓝 (gammaLog t x)) := by
  have h₁ : 0 < (xy x t).re := by rwa [xy_re]
  have h₂ : 0 < (x : ℂ).re := hx
  have hi := ((Complex.GammaSeq_tendsto_Gamma _).norm.log
    (norm_ne_zero_iff.mpr (Complex.Gamma_ne_zero_of_re_pos h₁))).sub
    ((Complex.GammaSeq_tendsto_Gamma _).norm.log
      (norm_ne_zero_iff.mpr (Complex.Gamma_ne_zero_of_re_pos h₂)))
  refine hi.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  rw [seq_entry h₁ hn,seq_entry h₂ hn,xy_re,Complex.ofReal_re,sub_sub_sub_cancel_left,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [gammaFactor_eq,show xy (x + j) t = xy x t + j by unfold xy; push_cast; ring,
    ← Complex.ofReal_natCast j,← Complex.ofReal_add,
    Complex.norm_of_nonneg (by positivity : 0 ≤ x + j)]

private lemma gammaLog_concave (t : ℝ) : ConcaveOn ℝ (Ioi 0) (gammaLog t) := by
  refine ⟨convex_Ioi _,fun x hx y hy a b ha hb hab ↦ ?_⟩
  have h := (convex_Ioi (0 : ℝ)) hx hy ha hb hab
  simp only [smul_eq_mul] at h ⊢
  have hl := ((gammaLog_limit t hx).const_mul a).add ((gammaLog_limit t hy).const_mul b)
  refine le_of_tendsto_of_tendsto' hl (gammaLog_limit t h) ?_
  intro n
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hi := (gammaFactor_concave t).2
    (show x + j ∈ Ioi (0 : ℝ) from add_pos_of_pos_of_nonneg hx (by positivity))
    (show y + j ∈ Ioi (0 : ℝ) from add_pos_of_pos_of_nonneg hy (by positivity)) ha hb hab
  simp only [smul_eq_mul] at hi
  rw [show a * (x + j) + b * (y + j) = a * x + b * y + j by
    linear_combination (j : ℝ) * hab] at hi
  exact hi

end GammaConcave

end SquarefreeMean

namespace SquarefreeMean
section GammaStep

open Set Metric Bornology Asymptotics


private def logHeight (t : ℝ) : ℝ := Real.log (1 + |t|)

private lemma logHeight_nonneg (t : ℝ) : 0 ≤ logHeight t :=
  Real.log_nonneg (le_add_of_nonneg_right (abs_nonneg _))

private lemma gammaLog_step (t : ℝ) {x : ℝ} (hx : 0 < x) :
    gammaLog t (x + 1) - gammaLog t x = Real.log (‖xy x t‖ / x) := by
  have hz : xy x t ≠ 0 := norm_pos_iff.mp (xy_norm_pos hx _)
  have h₁ := Complex.Gamma_ne_zero_of_re_pos (by rwa [xy_re] : 0 < (xy x t).re)
  have h₂ := Complex.Gamma_ne_zero_of_re_pos (by simpa using hx : 0 < (x : ℂ).re)
  rw [gammaLog,gammaLog,show xy (x + 1) t = xy x t + 1 by unfold xy; push_cast; ring,
    Complex.ofReal_add,Complex.ofReal_one,Complex.Gamma_add_one _ hz,
    Complex.Gamma_add_one _ (Complex.ofReal_ne_zero.mpr hx.ne'),norm_mul,norm_mul,
    Complex.norm_of_nonneg hx.le,Real.log_mul (norm_ne_zero_iff.mpr hz) (norm_ne_zero_iff.mpr h₁),
    Real.log_mul hx.ne' (norm_ne_zero_iff.mpr h₂),Real.log_div (norm_ne_zero_iff.mpr hz) hx.ne']
  ring

private lemma gammaLog_approx (t : ℝ) {x : ℝ} (hx : x ∈ Icc (1 / 16 : ℝ) 1) :
    |gammaLog t (x + 1) - gammaLog t x - logHeight (2 * t)| ≤ Real.log 16 := by
  have hp : 0 < x := by linarith [hx.1]
  have hu : 1 + |2 * t| ≤ 16 * (‖xy x t‖ / x) := by
    have h₁ := Complex.re_le_norm (xy x t)
    have h₂ := Complex.abs_im_le_norm (xy x t)
    rw [xy_re] at h₁
    rw [xy_im] at h₂
    rw [abs_mul,abs_of_pos (by norm_num : (0 : ℝ) < 2), ← mul_div_assoc,le_div_iff₀ hp]
    nlinarith [hx.2,abs_nonneg t]
  have hv : ‖xy x t‖ / x ≤ 16 * (1 + |2 * t|) := by
    have h := Complex.norm_le_abs_re_add_abs_im (xy x t)
    rw [xy_re,xy_im,abs_of_pos hp] at h
    rw [abs_mul,abs_of_pos (by norm_num : (0 : ℝ) < 2),div_le_iff₀ hp]
    nlinarith [hx.1,abs_nonneg t]
  have hh := Real.log_le_log (by positivity) hu
  have hh' := Real.log_le_log (div_pos (xy_norm_pos hp t) hp) hv
  rw [Real.log_mul (by norm_num) (div_pos (xy_norm_pos hp t) hp).ne'] at hh
  rw [Real.log_mul (by norm_num) (by positivity)] at hh'
  rw [gammaLog_step t hp,logHeight,abs_le]
  constructor <;> linarith

private lemma gammaLog_bounds (t : ℝ) {a b : ℝ} (ha : 1 / 16 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    |gammaLog t b - gammaLog t a - (b - a) * logHeight (2 * t)| ≤
      3 * Real.log 16 := by
  have hp : 0 < a := by linarith
  have hd := sub_pos.mpr hab
  have hl := gammaLog_approx t (show a ∈ Icc (1 / 16 : ℝ) 1 from ⟨ha,hab.le.trans hb⟩)
  have hu := gammaLog_approx t (show b ∈ Icc (1 / 16 : ℝ) 1 from ⟨ha.trans hab.le,hb⟩)
  have he := mul_le_mul_of_nonneg_left (abs_le.mp hl).1 hd.le
  have he' := mul_le_mul_of_nonneg_left (abs_le.mp hl).2 hd.le
  have hh := mul_le_of_le_one_left (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 16))
    (by linarith : b - a ≤ 1)
  have hj := (gammaLog_concave t).2 (show a ∈ Ioi (0 : ℝ) from hp)
    (show a + 1 ∈ Ioi (0 : ℝ) from by change 0 < a + 1; linarith)
    (by linarith : 0 ≤ 1 - (b - a)) hd.le (by ring)
  simp only [smul_eq_mul] at hj
  rw [show (1 - (b - a)) * a + (b - a) * (a + 1) = b by ring] at hj
  have hk := (gammaLog_concave t).slope_anti_adjacent hp
    (show b + 1 ∈ Ioi (0 : ℝ) from by change 0 < b + 1; linarith)
    (lt_add_one a) (by linarith)
  rw [show b + 1 - (a + 1) = b - a by ring,add_sub_cancel_left,div_one,div_le_iff₀ hd] at hk
  rw [abs_le]
  constructor <;> linarith [(abs_le.mp hl).2,(abs_le.mp hu).1]

private lemma real_gamma_compact :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Icc (1 / 16 : ℝ) 1, |Real.log ‖Complex.Gamma x‖| ≤ C := by
  have hc : ContinuousOn (fun x : ℝ ↦ Real.log ‖Complex.Gamma x‖) (Icc (1 / 16 : ℝ) 1) := by
    intro x hx
    have hp : 0 < (x : ℂ).re := by simpa using (by linarith [hx.1] : 0 < x)
    have hn (m : ℕ) : (x : ℂ) ≠ -m := fun e ↦ by
      rw [e,Complex.neg_re,Complex.natCast_re] at hp
      linarith [Nat.cast_nonneg (α := ℝ) m]
    exact (((Complex.continuousAt_Gamma _ hn).comp Complex.continuous_ofReal.continuousAt).norm.log
      (norm_ne_zero_iff.mpr (Complex.Gamma_ne_zero_of_re_pos hp))).continuousWithinAt
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  refine ⟨max C 0,le_max_right _ _,fun x hx ↦ ?_⟩
  exact (Real.norm_eq_abs _).ge.trans ((hC _ hx).trans (le_max_left _ _))

end GammaStep

end SquarefreeMean

namespace SquarefreeMean
section GammaFunctional

open Set Metric Bornology Asymptotics


private lemma gammaR_log {z : ℂ} (hz : 0 < z.re) :
    Real.log ‖z.Gammaℝ‖ =
      -(z.re / 2) * Real.log Real.pi +
        (gammaLog (z.im / 2) (z.re / 2) + Real.log ‖Complex.Gamma (↑(z.re / 2))‖) := by
  have h : 0 < (z / 2).re := by rw [Complex.div_ofNat_re]; positivity
  have he : xy (z.re / 2) (z.im / 2) = z / 2 := by
    apply Complex.ext
    · rw [xy_re,Complex.div_ofNat_re]
    · rw [xy_im,Complex.div_ofNat_im]
  rw [Complex.Gammaℝ_def,norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos,
    Real.log_mul (by positivity) (norm_ne_zero_iff.mpr (Complex.Gamma_ne_zero_of_re_pos h)),
    Real.log_rpow Real.pi_pos,Complex.div_ofNat_re,Complex.neg_re,neg_div,
    gammaLog,he,sub_add_cancel]

private lemma gammaR_bounds :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, z.re ∈ Icc (1 / 8) (7 / 16) →
      |Real.log ‖(1 - z).Gammaℝ‖ - Real.log ‖z.Gammaℝ‖ -
        (1 / 2 - z.re) * logHeight z.im| ≤ C := by
  obtain ⟨B,hB,hb⟩ := real_gamma_compact
  have hp := Real.log_nonneg (by linarith [Real.pi_gt_three] : 1 ≤ Real.pi)
  have hl := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 16)
  refine ⟨Real.log Real.pi + 3 * Real.log 16 + 2 * B, by positivity, fun z hz ↦ ?_⟩
  have ha : z.re / 2 ∈ Icc (1 / 16 : ℝ) 1 := ⟨by linarith [hz.1],by linarith [hz.2]⟩
  have hd : (1 - z.re) / 2 ∈ Icc (1 / 16 : ℝ) 1 := ⟨by linarith [hz.2],by linarith [hz.1]⟩
  have h := gammaLog_bounds (z.im / 2) ha.1 (by linarith [hz.2] :
    z.re / 2 < (1 - z.re) / 2) hd.2
  rw [mul_div_cancel₀ _ two_ne_zero] at h
  have hr : 0 < (conj (1 - z)).re := by simp; linarith [hz.2]
  have hh : ‖(1 - z).Gammaℝ‖ = ‖(conj (1 - z)).Gammaℝ‖ := by
    rw [Complex.Gammaℝ_conj,Complex.norm_conj]
  rw [hh,gammaR_log hr,gammaR_log (by linarith [hz.1] : 0 < z.re),Complex.conj_re,
    Complex.conj_im,Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im,
    zero_sub,neg_neg,abs_le]
  obtain ⟨h₁,h₂⟩ := abs_le.mp h
  obtain ⟨h₃,h₄⟩ := abs_le.mp (hb _ ha)
  obtain ⟨h₅,h₆⟩ := abs_le.mp (hb _ hd)
  have hu := mul_le_mul_of_nonneg_right (show 0 ≤ z.re by linarith [hz.1]) hp
  have hv := mul_le_mul_of_nonneg_right (show z.re ≤ 1 by linarith [hz.2]) hp
  constructor <;> linarith

private lemma nonzero_strip (rh : RiemannHypothesis) {z : ℂ}
    (hz : z.re ∈ Ioo (0 : ℝ) 1) (h : z.re ≠ 1 / 2) :
    riemannZeta z ≠ 0 :=
  fun he ↦ h (rh z he (pos_nontrivial hz.1) (fun e ↦ by
    have h1 := hz.2
    norm_num [e] at h1))

private lemma functional_log (rh : RiemannHypothesis) {z : ℂ} (hz : z.re ∈ Icc (1 / 8) (7 / 16)) :
    Real.log ‖riemannZeta z‖ =
      Real.log ‖riemannZeta (1 - z)‖ + Real.log ‖(1 - z).Gammaℝ‖ - Real.log ‖z.Gammaℝ‖ := by
  have hp : 0 < z.re := by linarith [hz.1]
  have hq : 0 < (1 - z).re := by rw [Complex.sub_re,Complex.one_re]; linarith [hz.2]
  have hn := nonzero_strip rh (show (1 - z).re ∈ Ioo (0 : ℝ) 1 from
    ⟨hq,by rw [Complex.sub_re,Complex.one_re]; linarith⟩) (by
      rw [Complex.sub_re,Complex.one_re]; linarith [hz.2])
  have h0 : z ≠ 0 := fun e ↦ by simp [e] at hp
  have h1 : 1 - z ≠ 0 := fun e ↦ by simp [e] at hq
  have hg := Complex.Gammaℝ_ne_zero_of_re_pos hp
  have hg' := Complex.Gammaℝ_ne_zero_of_re_pos hq
  have he : riemannZeta (1 - z) * (1 - z).Gammaℝ = completedRiemannZeta z := by
    rw [riemannZeta_def_of_ne_zero h1,completedRiemannZeta_one_sub,div_mul_cancel₀ _ hg']
  rw [riemannZeta_def_of_ne_zero h0,← he,norm_div,norm_mul,
    Real.log_div (mul_ne_zero (norm_ne_zero_iff.mpr hn) (norm_ne_zero_iff.mpr hg'))
      (norm_ne_zero_iff.mpr hg),Real.log_mul (norm_ne_zero_iff.mpr hn) (norm_ne_zero_iff.mpr hg')]

end GammaFunctional

end SquarefreeMean

namespace SquarefreeMean
section ZetaLogs

open Set Metric Bornology Asymptotics


private lemma log_double (t : ℝ) :
    logHeight t ≤ logHeight (2 * t) ∧
      logHeight (2 * t) ≤ logHeight t + Real.log 2 := by
  unfold logHeight
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),← Real.log_mul (by positivity) (by norm_num)]
  exact ⟨Real.log_le_log (by positivity) (by linarith [abs_nonneg t]),
    Real.log_le_log (by positivity) (by linarith)⟩

private lemma zeta_ratio_bounds {s : ℂ} (hs : s.re ∈ Icc (9 / 16) (7 / 8)) :
    ‖riemannZeta s‖ ≤ 9 * ‖normZeta s‖ ∧ ‖normZeta s‖ ≤ 9 * ‖riemannZeta s‖ := by
  have h0 : 1 / 2 ≤ ‖s‖ := (by linarith [hs.1] : 1 / 2 ≤ s.re).trans (Complex.re_le_norm _)
  have h1 : 1 / 8 ≤ ‖s - 1‖ := by
    have h := Complex.re_le_norm (1 - s)
    rw [Complex.sub_re,Complex.one_re,norm_sub_rev] at h
    linarith [hs.2]
  have hp : 0 < ‖s‖ := by linarith
  have hq : 0 < ‖s - 1‖ := by linarith
  have h₀ := norm_pos_iff.mp hp
  have h₁ := sub_ne_zero.mp (norm_pos_iff.mp hq)
  have hu : ‖s - 1‖ ≤ 9 * ‖s‖ := (norm_sub_le _ _).trans (by rw [norm_one]; linarith)
  have hv : ‖s‖ ≤ 9 * ‖s - 1‖ := by
    have h := norm_sub_norm_le s 1
    rw [norm_one] at h
    linarith
  rw [normZeta_eq h₀ h₁,show 1 - s⁻¹ = (s - 1) / s by field_simp,norm_mul,norm_div]
  constructor
  · rw [← mul_assoc]
    exact le_mul_of_one_le_left (norm_nonneg _) (by rw [← mul_div_assoc,one_le_div hp]; exact hv)
  · exact mul_le_mul_of_nonneg_right ((div_le_iff₀ hp).mpr hu) (norm_nonneg _)

private lemma log_right (rh : RiemannHypothesis) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, s.re ∈ Icc (9 / 16) (7 / 8) →
      |Real.log ‖riemannZeta s‖| ≤ C + 1 / 32 * logHeight s.im := by
  obtain ⟨K,hK,h⟩ := subpower rh (by norm_num : (0 : ℝ) < 1 / 16)
    (by norm_num : (0 : ℝ) < 1 / 32)
  have hp := zero_lt_one.trans_le hK
  refine ⟨Real.log (9 * K),Real.log_nonneg (by linarith),fun s hs ↦ ?_⟩
  obtain ⟨hu,hv⟩ := h s ⟨by linarith [hs.1],by linarith [hs.2]⟩
  obtain ⟨h₁,h₂⟩ := zeta_ratio_bounds hs
  have hn := nonzero_strip rh (show s.re ∈ Ioo (0 : ℝ) 1 from
    ⟨by linarith [hs.1],by linarith [hs.2]⟩) (by linarith [hs.1])
  have ha : ‖riemannZeta s‖ ≤ 9 * K * (1 + |s.im|) ^ (1 / 32 : ℝ) := by
    rw [mul_assoc]
    exact h₁.trans (mul_le_mul_of_nonneg_left hu (by norm_num))
  have hb : 1 ≤ 9 * K * (1 + |s.im|) ^ (1 / 32 : ℝ) * ‖riemannZeta s‖ := by
    refine hv.trans ?_
    exact (mul_le_mul_of_nonneg_left h₂ (by positivity)).trans_eq (by ring)
  have hi := Real.log_le_log (norm_pos_iff.mpr hn) ha
  have hj := Real.log_le_log zero_lt_one hb
  rw [Real.log_one,Real.log_mul (by positivity) (norm_ne_zero_iff.mpr hn)] at hj
  rw [Real.log_mul (by positivity) (by positivity),Real.log_rpow (by positivity)] at hi hj
  rw [logHeight,abs_le]
  exact ⟨by linarith,hi⟩

private lemma log_sides (rh : RiemannHypothesis) :
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ s : ℂ, s.re ∈ Icc (1 / 8) (7 / 16) →
        |Real.log ‖riemannZeta s‖ - (1 / 2 - s.re) * logHeight s.im| ≤
          C + 1 / 32 * logHeight s.im) ∧
      (∀ s : ℂ, s.re ∈ Icc (9 / 16) (7 / 8) →
        |Real.log ‖riemannZeta s‖| ≤ C + 1 / 32 * logHeight s.im) := by
  obtain ⟨C,hC,h⟩ := log_right rh
  obtain ⟨D,hD,g⟩ := gammaR_bounds
  refine ⟨C + D,by positivity,fun s hs ↦ ?_,fun s hs ↦ (h s hs).trans (by linarith)⟩
  have hi := h (1 - s) (by rw [Complex.sub_re,Complex.one_re]; constructor <;>
    linarith [hs.1,hs.2])
  have hu := abs_le.mp (g s hs)
  rw [Complex.sub_im,Complex.one_im,zero_sub,show logHeight (-s.im) = logHeight s.im by
    simp [logHeight]] at hi
  rw [functional_log rh hs,abs_le]
  constructor <;> linarith [(abs_le.mp hi).1,(abs_le.mp hi).2,hu.1,hu.2]

private lemma log_quotient (rh : RiemannHypothesis) :
    ∃ C : ℝ, ∀ s : ℂ, s.re = 1 / 8 ∨ s.re ∈ Icc (3 / 8) (7 / 16) →
      Real.log ‖riemannZeta s‖ - Real.log ‖riemannZeta (2 * s)‖ ≤
        C + 1 / 4 * logHeight s.im := by
  obtain ⟨C,_,hl,hr⟩ := log_sides rh
  refine ⟨2 * C + Real.log 2, fun s hs ↦ ?_⟩
  have hw : s.re ∈ Icc (1 / 8) (7 / 16) := by
    rcases hs with h | h
    · rw [h]; constructor <;> norm_num
    · exact ⟨by linarith [h.1], h.2⟩
  have hu := (abs_le.mp (hl s hw)).2
  have hp := logHeight_nonneg s.im
  have hq := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
  obtain ⟨he,hf⟩ := log_double s.im
  have h₁ : (2 * s).im = 2 * s.im := by simp
  have h₂ : (2 * s).re = 2 * s.re := by simp
  rcases hs with hs | hs
  · have hv := (abs_le.mp (hl (2 * s) (by rw [h₂,hs]; constructor <;> norm_num))).1
    rw [h₁,h₂,hs] at hv
    rw [hs] at hu
    linarith
  · have hv := (abs_le.mp (hr (2 * s) (by rw [h₂]; constructor <;> linarith [hs.1,hs.2]))).1
    rw [h₁] at hv
    linarith [mul_le_mul_of_nonneg_right hs.1 hp]

end ZetaLogs

end SquarefreeMean

namespace SquarefreeMean
section Side

open Set Metric Bornology Asymptotics


private lemma side_coordinates {z : ℂ} (hz : z.re = leftLine ∨ z.re ∈ Icc (-leftLine) (-(3 / 2) * leftLine)) :
    (spectralPoint z).re = 1 / 8 ∨ (spectralPoint z).re ∈ Icc (3 / 8) (7 / 16) := by
  have h : 2 * Real.pi * leftLine = -1 / 8 := by
    rw [leftLine,mul_div_cancel₀ _ (by positivity)]
  rw [spectral_re]
  rcases hz with h₁ | h₁
  · left
    rw [h₁,h]; norm_num
  · right
    have ha := mul_le_mul_of_nonneg_left h₁.1 (by positivity : 0 ≤ 2 * Real.pi)
    have hb := mul_le_mul_of_nonneg_left h₁.2 (by positivity : 0 ≤ 2 * Real.pi)
    constructor <;> linarith

private lemma side_quotient (rh : RiemannHypothesis) {C : ℝ}
    {s : ℂ} (hs : s.re = 1 / 8 ∨ s.re ∈ Icc (3 / 8) (7 / 16))
    (h : Real.log ‖riemannZeta s‖ - Real.log ‖riemannZeta (2 * s)‖ ≤
      C + 1 / 4 * logHeight s.im) :
    ‖analyticSquare s‖ ≤
      (9 * Real.exp C + 9 * ‖(riemannZeta 2)⁻¹‖) * (1 + |s.im|) ^ (-(3 / 4 : ℝ)) := by
  have hu : 1 / 8 ≤ s.re ∧ s.re ≤ 7 / 16 := by
    rcases hs with h | h
    · rw [h]; constructor <;> norm_num
    · exact ⟨by linarith [h.1],h.2⟩
  have h₂ : (2 * s).re = 2 * s.re := by simp
  have h₀ : s ≠ 0 := fun e ↦ by norm_num [e] at hu
  have h₁ : s ≠ 1 := fun e ↦ by norm_num [e] at hu
  have ht : 2 * s ≠ 1 := fun e ↦ by
    rw [e,Complex.one_re] at h₂
    linarith [hu.2]
  have ha := nonzero_strip rh (show s.re ∈ Ioo (0 : ℝ) 1 from
    ⟨by linarith [hu.1],by linarith [hu.2]⟩) (by linarith [hu.2])
  have hb := nonzero_strip rh (show (2 * s).re ∈ Ioo (0 : ℝ) 1 from
    ⟨by linarith [hu.1],by linarith [hu.2]⟩) (by
      rcases hs with h | h
      · linarith
      · linarith [h.1])
  let H := 1 + |s.im|
  have hp : 0 < H := by unfold H; positivity
  have hq : 1 ≤ H := le_add_of_nonneg_right (abs_nonneg _)
  have he : ‖riemannZeta s‖ / ‖riemannZeta (2 * s)‖ ≤ Real.exp C * H ^ (1 / 4 : ℝ) := by
    rw [Real.rpow_def_of_pos hp,mul_comm (Real.log _),← Real.exp_add,← Real.log_le_iff_le_exp
      (div_pos (norm_pos_iff.mpr ha) (norm_pos_iff.mpr hb)),
      Real.log_div (norm_ne_zero_iff.mpr ha) (norm_ne_zero_iff.mpr hb)]
    exact h
  have hi : H ≤ 9 * ‖s‖ := by
    unfold H
    linarith [hu.1,Complex.abs_im_le_norm s,Complex.re_le_norm s]
  have hj : H ≤ 9 * ‖s - 1‖ := by
    unfold H
    have hx := Complex.re_le_norm (1 - s)
    have hy := Complex.abs_im_le_norm (s - 1)
    rw [Complex.sub_re,Complex.one_re,norm_sub_rev] at hx
    rw [Complex.sub_im,Complex.one_im,sub_zero] at hy
    linarith [hu.2]
  have hk : H ^ (1 / 4 : ℝ) / H = H ^ (-(3 / 4 : ℝ)) := by
    rw [← Real.rpow_sub_one hp.ne' (1 / 4)]
    norm_num
  rw [analyticSquare_eq h₀ h₁ ht hb,corrected,add_mul]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · rw [transform,norm_div,norm_mul,mul_comm ‖s‖,← div_div]
    calc
      _ ≤ (Real.exp C * H ^ (1 / 4 : ℝ)) / (H / 9) :=
        div_le_div₀ (by positivity) he (by positivity) ((div_le_iff₀' (by norm_num)).mpr hi)
      _ = 9 * Real.exp C * H ^ (-(3 / 4 : ℝ)) := by rw [← hk]; field_simp
  · rw [norm_div]
    calc
      _ ≤ (‖(riemannZeta 2)⁻¹‖ * H ^ (1 / 4 : ℝ)) / (H / 9) :=
        div_le_div₀ (by positivity) (le_mul_of_one_le_right (norm_nonneg _)
          (Real.one_le_rpow hq (by norm_num))) (by positivity) ((div_le_iff₀' (by norm_num)).mpr hj)
      _ = 9 * ‖(riemannZeta 2)⁻¹‖ * H ^ (-(3 / 4 : ℝ)) := by rw [← hk]; field_simp

/-- The uniform power saving on both sides of the reflected strip. -/
theorem side_decay (rh : RiemannHypothesis) : SideDecay := by
  obtain ⟨C,h⟩ := log_quotient rh
  refine ⟨9 * Real.exp C + 9 * ‖(riemannZeta 2)⁻¹‖,by positivity,fun z hz ↦ ?_⟩
  have hs := side_coordinates hz
  refine (side_quotient rh hs (h _ hs)).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  apply Real.rpow_le_rpow_of_nonpos (by positivity) _ (by norm_num)
  rw [spectral_im,abs_mul,abs_of_pos (by positivity : 0 < 2 * Real.pi)]
  exact add_le_add (le_refl _) (le_mul_of_one_le_left (abs_nonneg _) (by linarith [Real.pi_gt_three]))

end Side

end SquarefreeMean

namespace SquarefreeMean
section Conclusion

open Set Metric Bornology Asymptotics


private lemma all_reflection (hc : Conditions) : ReflectionInput :=
  ⟨shift_bounds hc.1 hc.2.1, spectral_contour hc.1
    (boundary_spectral hc (boundary_from_side hc (side_decay hc.1)))⟩

/-- The convolution family with all approximation and tail estimates proved. -/
theorem squarefree_approximation (hc : Conditions) :
    ∃ H, SmoothedApproximation H :=
  approximation_exists hc (all_reflection hc)

/-- Equation (11) for every finite selection of zeros. -/
theorem squarefree_residual (hc : Conditions) (B : Finset ZeroZeta) :
    Tendsto (fun T ↦ meanSquare (signal - poly frequency coefficient B) 0 T) atTop
      (𝓝 ((∑' ρ, ‖coefficient ρ‖ ^ 2) - ∑ ρ ∈ B, ‖coefficient ρ‖ ^ 2)) :=
  residual_from_reflection hc (all_reflection hc) B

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
  have h := criterion_from_side fun hc ↦ side_decay hc.1
  refine ⟨⟨fun hl ↦ ?_,fun hc ↦ ?_⟩,squarefree_obstruction.1,h⟩
  · exact not_not.mp fun hn ↦ hl.ne (ENNReal.tendsto_ofReal_nhds_top.mpr (h.2.1 hn)).liminf_eq
  · rw [(ENNReal.tendsto_ofReal (h.1 hc)).liminf_eq]
    exact ENNReal.ofReal_lt_top

/-- The extended nonnegative limit exists, is finite exactly in the
three-condition case, and then equals the full squared residue sum. -/
theorem extended_logarithmic_limit :
    ∃ L : ℝ≥0∞, Tendsto (fun X ↦ ENNReal.ofReal (logMean X)) atTop (𝓝 L) ∧
      (L < ∞ ↔ Conditions) ∧ (Conditions → L = ∑' ρ, ENNReal.ofReal (‖coefficient ρ‖ ^ 2)) := by
  obtain ⟨_,_,hf,hd,_⟩ := squarefree_criterion
  by_cases hc : Conditions
  · exact ⟨_,ENNReal.tendsto_ofReal (hf hc),iff_of_true ENNReal.ofReal_lt_top hc,
      fun _ ↦ ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hc.2.2⟩
  · exact ⟨∞, ENNReal.tendsto_ofReal_nhds_top.mpr (hd hc),
      iff_of_false (lt_irrefl _) hc, fun h ↦ (hc h).elim⟩

end Conclusion

end SquarefreeMean

namespace SquarefreeMean
section Layer

open Set Metric Bornology Asymptotics


variable {w : ℝ → ℝ} {T : ℝ}

private def weightDeriv (w : ℝ → ℝ) (x : ℝ) : ℂ := ↑(-deriv w x)

private lemma test_weight_integrable (hw : ContDiff ℝ (⊤ : ℕ∞) w) :
    IntegrableOn (weightDeriv w) (Ioc 0 1) :=
  have hc := (contDiff_infty_iff_deriv.mp hw).2.continuous
  (Complex.continuous_ofReal.comp hc.neg).integrableOn_Icc.mono_set Ioc_subset_Icc_self

private lemma test_layer (hw : ContDiff ℝ (⊤ : ℕ∞) w) (h1 : w 1 = 0) {a : ℝ} (ha : a ≤ 1) :
    (∫ x in Icc a 1, weightDeriv w x) = ↑(w a) := by
  obtain ⟨hd,hc⟩ := contDiff_infty_iff_deriv.mp hw
  unfold weightDeriv
  rw [integral_Icc_eq_integral_Ioc,integral_complex_ofReal,integral_neg,
    ← intervalIntegral.integral_of_le ha, intervalIntegral.integral_deriv_eq_sub
      (fun _ _ ↦ hd _) (hc.continuous.intervalIntegrable _ _),h1,zero_sub,neg_neg]

private def testPrimitive (f : ℝ → ℂ) (w : ℝ → ℝ) (T x : ℝ) : ℂ :=
  (∫ t in Ioc 0 (x * T), f t) * weightDeriv w x

private lemma integrated_layers (hw : ContDiff ℝ (⊤ : ℕ∞) w) (h1 : w 1 = 0)
    (ht : 0 < T) {f : ℝ → ℂ} (hf : IntegrableOn f (Ioc 0 T)) :
    IntegrableOn (testPrimitive f w T) (Ioc 0 1) ∧
    (∫ x in Ioc 0 1, testPrimitive f w T x) = ∫ t in Ioc 0 T, f t * ↑(w (t / T)) := by
  let S := {p : ℝ × ℝ | 0 < p.1 ∧ p.1 ≤ p.2 * T}
  let G := fun t x ↦ S.indicator (fun p ↦ f p.1 * weightDeriv w p.2) (t,x)
  have hs : MeasurableSet S :=
    (measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_le measurable_fst (measurable_snd.mul_const _))
  have hi : Integrable (Function.uncurry G)
      ((volume.restrict (Ioc 0 T)).prod (volume.restrict (Ioc 0 1))) :=
    (Integrable.mul_prod hf (test_weight_integrable hw)).indicator hs
  have hx (x : ℝ) (h : x ∈ Ioc (0 : ℝ) 1) :
      (∫ t in Ioc 0 T, G t x) = testPrimitive f w T x := by
    have he : (fun t ↦ G t x) = (Ioc 0 (x * T)).indicator (fun t ↦ f t * weightDeriv w x) := by
      funext t
      simp only [G,S,Set.indicator,mem_ofPred_eq,mem_Ioc]
    change (∫ t in Ioc 0 T, (fun u ↦ G u x) t) = _
    rw [he,setIntegral_indicator measurableSet_Ioc,inter_eq_right.mpr
      (Ioc_subset_Ioc_right (mul_le_of_le_one_left ht.le h.2)),integral_mul_const]
    rfl
  have hy (t : ℝ) (h : t ∈ Ioc 0 T) : (∫ x in Ioc 0 1, G t x) = f t * ↑(w (t / T)) := by
    have ha : 0 < t / T := div_pos h.1 ht
    have hb : t / T ≤ 1 := (div_le_one ht).mpr h.2
    have he : EqOn (G t) ((Icc (t / T) 1).indicator (fun x ↦ f t * weightDeriv w x))
        (Ioc (0 : ℝ) 1) := by
      intro x hh
      simp only [G,S,Set.indicator,mem_ofPred_eq,mem_Icc,hh.2,h.1,div_le_iff₀ ht,
        true_and,and_true]
    rw [setIntegral_congr_fun measurableSet_Ioc he,setIntegral_indicator measurableSet_Icc,
      inter_eq_right.mpr (show Icc (t / T) 1 ⊆ Ioc 0 1 from fun _ h' ↦
        ⟨ha.trans_le h'.1,h'.2⟩),integral_const_mul,test_layer hw h1 hb]
  have hk : IntegrableOn (fun x ↦ ∫ t in Ioc 0 T, G t x) (Ioc 0 1) := hi.integral_prod_right
  have hu := integral_integral_swap hi
  refine ⟨hk.congr_fun hx measurableSet_Ioc,?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioc hx,setIntegral_congr_fun measurableSet_Ioc hy] at hu
  exact hu.symm

private lemma derivative_average (hw : ContDiff ℝ (⊤ : ℕ∞) w) (h1 : w 1 = 0) :
    (∫ x in Ioc (0 : ℝ) 1, (x : ℂ) * weightDeriv w x) = ↑(∫ t in Ioo (0 : ℝ) 1, w t) := by
  have h := (integrated_layers hw h1 zero_lt_one
    (f := fun _ ↦ (1 : ℂ)) (integrable_const _)).2
  have he (x : ℝ) (hx : x ∈ Ioc (0 : ℝ) 1) :
      testPrimitive (fun _ ↦ 1) w 1 x = (x : ℂ) * weightDeriv w x := by
    rw [testPrimitive,mul_one,setIntegral_const,measureReal_def,Real.volume_Ioc,sub_zero,
      ENNReal.toReal_ofReal hx.1.le,Complex.real_smul,mul_one]
  rw [setIntegral_congr_fun measurableSet_Ioc he] at h
  simpa only [one_mul,div_one,integral_complex_ofReal,integral_Ioc_eq_integral_Ioo] using! h

end Layer

end SquarefreeMean

namespace SquarefreeMean
section SmoothWeight

open Set Metric Bornology Asymptotics


private def modeProduct (v t : ℝ) : ℂ := signal t * conj (wave v t)

private lemma prefix_bound (v : ℝ) {x T C : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) (ht : 0 < T)
    (hb : meanSquare signal 0 T ≤ C) :
    ‖(∫ t in Ioc 0 (x * T), modeProduct v t) / (T : ℂ)‖ ≤ √C := by
  have hp := mul_pos hx.1 ht
  have hi := mul_le_of_le_one_left ht.le hx.2
  have hC := (mean_nonneg signal (x := 0) (y := T) (by simpa)).trans hb
  have h := signal_localL2 0 T
  have hj : (∫ t in Ioc 0 (x * T), ‖signal t‖ ^ 2) ≤ C * T := by
    rw [meanSquare,sub_zero,div_le_iff₀ ht] at hb
    exact (integral_mono_measure (Measure.restrict_mono (Ioc_subset_Ioc_right hi) le_rfl)
      (Eventually.of_forall fun _ ↦ sq_nonneg _)
      ((memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mp h)).trans hb
  have hk : (∫ t in Ioc 0 (x * T), ‖wave v t‖ ^ 2) ≤ T := by
    simpa only [norm_wave,one_pow,setIntegral_const,measureReal_def,Real.volume_Ioc,sub_zero,
      ENNReal.toReal_ofReal hp.le,smul_eq_mul,mul_one] using hi
  rw [norm_div,Complex.norm_of_nonneg ht.le,div_le_iff₀ ht]
  refine (integral_cs signal_localL2 (wave_L2 v) (x * T)).trans ?_
  exact (mul_le_mul (Real.sqrt_le_sqrt hj) (Real.sqrt_le_sqrt hk) (Real.sqrt_nonneg _)
    (Real.sqrt_nonneg _)).trans_eq (by rw [Real.sqrt_mul hC,mul_assoc,Real.mul_self_sqrt ht.le])

private lemma prefix_limit (hc : Conditions) {U : ℕ → ℝ} (hu : Tendsto U atTop atTop)
    (ρ : ZeroZeta) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun j ↦ (∫ t in Ioc 0 (x * U j), modeProduct (frequency ρ) t) / (U j : ℂ))
      atTop (𝓝 (coefficient ρ * x)) := by
  have hs : Tendsto (fun T ↦ meanSquare signal 0 T) atTop
      (𝓝 (∑' ρ, ‖coefficient ρ‖ ^ 2)) := by
    have he : poly frequency coefficient ∅ = 0 := by funext t; simp [poly]
    simpa [he] using squarefree_residual hc ∅
  have hk := hu.const_mul_atTop hx
  have hb : BoundedMeans (fun j ↦ x * U j) :=
    ⟨_ , ((hs.comp hk).eventually_lt_const (lt_add_one _)).mono fun _ h ↦ h.le⟩
  refine ((fourier_from_means hk hb ρ).mul_const (x : ℂ)).congr' ?_
  filter_upwards [hu.eventually (eventually_gt_atTop 0)] with j hj
  simp only [corr,sub_zero,Complex.ofReal_mul,modeProduct]
  have hn := Complex.ofReal_ne_zero.mpr hx.ne'
  field_simp

private lemma test_representation {w : ℝ → ℝ} (hw : ContDiff ℝ (⊤ : ℕ∞) w) (h1 : w 1 = 0)
    (v : ℝ) {T : ℝ} (ht : 0 < T) :
    (∫ x in Ioc (0 : ℝ) 1, testPrimitive (modeProduct v) w T x / T) =
    corr signal (testWave v w T) 0 T := by
  have hi : IntegrableOn (modeProduct v) (Ioc 0 T) :=
    integrable_corr signal_localL2 (wave_L2 v) 0 T
  rw [integral_div,(integrated_layers hw h1 ht hi).2]
  simp only [modeProduct,corr,sub_zero,testWave,map_mul,Complex.conj_ofReal,mul_assoc]

/-- The original smooth tests on any sequence with bounded means.
This is a consequence of the complete criterion via integration over prefixes. -/
theorem smooth_tests_from_means {U : ℕ → ℝ} (hu : Tendsto U atTop atTop)
    (hb : BoundedMeans U) : SmoothTests U := by
  intro ρ w hw hs
  obtain ⟨C,hC⟩ := hb
  have hc := (conditions_from_means hu hC).1
  have h1 : w 1 = 0 := image_eq_zero_of_notMem_tsupport (fun he ↦ (lt_irrefl _) (hs he).2)
  let F := fun j x ↦ testPrimitive (modeProduct (frequency ρ)) w (U j) x / (U j : ℂ)
  let f := fun x : ℝ ↦ coefficient ρ * (x * weightDeriv w x)
  let ν := volume.restrict (Ioc (0 : ℝ) 1)
  have hi : ∀ᶠ j in atTop, AEStronglyMeasurable (F j) ν := by
    filter_upwards [hu.eventually (eventually_gt_atTop 0)] with j hj
    have h : IntegrableOn (modeProduct (frequency ρ)) (Ioc 0 (U j)) :=
      integrable_corr signal_localL2 (wave_L2 _) _ _
    exact (Integrable.div_const (integrated_layers hw h1 hj h).1 _).aestronglyMeasurable
  have hlim : Tendsto (fun j ↦ ∫ x, F j x ∂ν) atTop (𝓝 (∫ x, f x ∂ν)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun x ↦ √C * ‖weightDeriv w x‖) hi ?_
      ((Integrable.norm (test_weight_integrable hw)).const_mul _) ?_
    · filter_upwards [hu.eventually (eventually_gt_atTop 0),hC] with j hj hc'
      refine ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦ ?_
      unfold F testPrimitive
      rw [mul_div_right_comm,norm_mul]
      exact mul_le_mul_of_nonneg_right (prefix_bound _ hx hj hc') (norm_nonneg _)
    · refine ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦ ?_
      simpa only [F,f,testPrimitive,mul_div_right_comm,mul_assoc] using!
        (prefix_limit hc hu ρ hx.1).mul_const (weightDeriv w x)
  unfold f ν at hlim
  rw [integral_const_mul,derivative_average hw h1] at hlim
  exact hlim.congr' ((hu.eventually (eventually_gt_atTop 0)).mono fun _ h ↦
    test_representation hw h1 _ h)

end SmoothWeight

end SquarefreeMean

/-!
# Distribution of the squarefree counting error

This sequel proves Corollary 2 of the manuscript, including the endpoint identity
in the extended reals and the equivalence with a pointwise fourth-root bound.
It does not decide whether the three hypotheses hold or the support is compact.
-/

open scoped NNReal

namespace SquarefreeMean
section Distribution

/-- Lebesgue measure on (0,T], normalized to mass one for T > 0. -/
def window (T : ℝ) : ProbabilityMeasure ℝ :=
  FiniteMeasure.normalize ⟨volume.restrict (Set.Ioc 0 T), inferInstance⟩

/-- Pushforward of normalized Lebesgue measure on (0,T]. Only positive T enter limits. -/
def empirical (T : ℝ) : ProbabilityMeasure ℝ :=
  (window T).map (fun t ↦ (signal t).re)

private lemma window_eq {T : ℝ} (hT : 0 < T) :
    (window T : Measure ℝ) = (ENNReal.ofReal T)⁻¹ • volume.restrict (Set.Ioc 0 T) :=
  let μ : FiniteMeasure ℝ := ⟨volume.restrict (Set.Ioc 0 T), inferInstance⟩
  have hμ : (μ : Measure ℝ) Set.univ = ENNReal.ofReal T := by
    simp [μ, Real.volume_Ioc]
  have hn : μ ≠ 0 := fun h ↦ (ENNReal.ofReal_pos.mpr hT).ne' (hμ.symm.trans (by simp [h]))
  (μ.toMeasure_normalize_eq_of_nonzero hn).trans (by
    rw [ENNReal.smul_def, ENNReal.coe_inv (μ.mass_nonzero_iff.mpr hn),
      FiniteMeasure.ennreal_mass, hμ]
    rfl)

private lemma measurable_real_signal : Measurable (fun t ↦ (signal t).re) :=
  have hm : Monotone count := fun _ _ h ↦ Nat.cast_le.mpr <| Finset.card_le_card <|
    Finset.filter_subset_filter Squarefree (Finset.Icc_subset_Icc_right (Nat.floor_mono h))
  (Real.measurable_exp.comp (measurable_id.neg.div_const 4)).mul
    ((hm.measurable.comp Real.measurable_exp).sub
      (measurable_const.mul Real.measurable_exp))

private lemma empirical_integral (f : ℝ → ℝ) (hf : Continuous f) (T : ℝ) :
    (∫ x, f x ∂(empirical T)) = ∫ t, f (signal t).re ∂(window T) :=
  integral_map measurable_real_signal.aemeasurable hf.aestronglyMeasurable

private lemma window_l2 {f : ℝ → ℂ} (hf : LocalL2 f) {T : ℝ} (ht : 0 < T) :
    MemLp f 2 (window T : Measure ℝ) := by
  simpa only [window_eq ht] using (hf 0 T).smul_measure
    (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr ht).ne')

private lemma window_square (f : ℝ → ℂ) {T : ℝ} (ht : 0 < T) :
    (∫ t, ‖f t‖ ^ 2 ∂(window T)) = meanSquare f 0 T := by
  simp [window_eq ht, integral_smul_measure, ENNReal.toReal_ofReal ht.le, meanSquare,
    div_eq_inv_mul]

private lemma empirical_square {T : ℝ} (ht : 0 < T) :
    Integrable (fun x : ℝ ↦ x ^ 2) (empirical T : Measure ℝ) ∧
      (∫ x : ℝ, x ^ 2 ∂(empirical T)) = meanSquare signal 0 T :=
  have h : (fun t ↦ (signal t).re ^ 2) = (fun t ↦ ‖signal t‖ ^ 2) :=
    funext fun t ↦ by
      simp only [signal, Complex.ofReal_re, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hi : Integrable (fun t ↦ (signal t).re ^ 2) (window T : Measure ℝ) :=
    h.symm ▸ (window_l2 signal_localL2 ht).norm.integrable_sq
  have hq : Continuous (fun x : ℝ ↦ x ^ 2) := continuous_id.pow 2
  ⟨(integrable_map_measure hq.aestronglyMeasurable
    measurable_real_signal.aemeasurable).mpr hi,
    (empirical_integral _ hq T).trans (h.symm ▸ window_square signal ht)⟩

private lemma signal_energy (hc : Conditions) :
    Tendsto (fun T ↦ meanSquare signal 0 T) atTop (𝓝 (∑' ρ, ‖coefficient ρ‖ ^ 2)) := by
  simpa [show poly frequency coefficient ∅ = 0 from
    funext fun _ ↦ Finset.sum_empty] using squarefree_residual hc ∅

private lemma bounded_moment_compact (C : ℝ) :
    IsCompact (closure {μ : ProbabilityMeasure ℝ |
      Integrable (fun x : ℝ ↦ x ^ 2) (μ : Measure ℝ) ∧ (∫ x : ℝ, x ^ 2 ∂μ) ≤ C}) :=
  isCompact_closure_of_isTightMeasureSet <|
    isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr fun ε he ↦
      have ht : Tendsto (fun r : ℝ ↦ ENNReal.ofReal (C / r)) atTop (𝓝 0) := by
        simpa only [ENNReal.ofReal_zero, id_eq] using ENNReal.tendsto_ofReal
          ((tendsto_const_nhds (x := C)).div_atTop (tendsto_id (α := ℝ)))
      let ⟨R, hr, hr'⟩ := ((eventually_gt_atTop (0 : ℝ)).and
        (ht.eventually_le_const he)).exists
      ⟨Metric.closedBall 0 (√R), isCompact_closedBall _ _, fun _ ⟨μ, hμ, e⟩ ↦ e ▸
        have hs : (Metric.closedBall (0 : ℝ) (√R))ᶜ ⊆ {x | R ≤ x ^ 2} :=
          fun x hx ↦
            have hx' : √R < |x| := by simpa [Real.dist_eq] using hx
            (Real.sq_sqrt hr.le).symm.le.trans ((pow_le_pow_left₀
              (Real.sqrt_nonneg R) hx'.le 2).trans_eq (sq_abs x))
        have hb := mul_meas_ge_le_integral_of_nonneg
          (Eventually.of_forall fun x ↦ sq_nonneg (x : ℝ)) hμ.1 R
        have hm := (le_div_iff₀' hr).mpr (hb.trans hμ.2)
        (measure_mono hs).trans ((ofReal_measureReal (μ := (μ : Measure ℝ)) (s := {x | R ≤ x ^ 2})).symm.le.trans
          ((ENNReal.ofReal_le_ofReal hm).trans hr'))⟩

private lemma cluster_law (hc : Conditions) :
    ∃ ν : ProbabilityMeasure ℝ, ∃ U : ℕ → ℝ,
      Tendsto U atTop atTop ∧ Tendsto (empirical ∘ U) atTop (𝓝 ν) :=
  let S := ∑' ρ, ‖coefficient ρ‖ ^ 2
  have ht : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hv := (ht.eventually (eventually_gt_atTop 0)).and
    (((signal_energy hc).comp ht).eventually_le_const (show S < S + 1 by linarith))
  let ⟨ν, _, φ, hφ, hν⟩ := (bounded_moment_compact (S + 1)).tendsto_subseq'
    (x := fun n : ℕ ↦ empirical n) (hv.frequently.mono fun _ h ↦
      subset_closure ⟨(empirical_square h.1).1,
        (empirical_square h.1).2.le.trans h.2⟩)
  ⟨ν, fun n ↦ φ n, ht.comp hφ.tendsto_atTop, hν⟩

private lemma small_residual (hc : Conditions) {ε : ℝ} (he : 0 < ε) :
    ∃ B : Finset ZeroZeta, ∀ᶠ T in atTop,
      (∫ t, ‖signal t - poly frequency coefficient B t‖ ^ 2 ∂(window T)) < ε :=
  let S := ∑' ρ, ‖coefficient ρ‖ ^ 2
  have hs : Tendsto (fun B : Finset ZeroZeta ↦ ∑ ρ ∈ B, ‖coefficient ρ‖ ^ 2)
      atTop (𝓝 S) := hc.2.2.hasSum
  let ⟨B, hb⟩ := (hs.eventually_const_lt (sub_lt_self S he)).exists
  have hr := (squarefree_residual hc B).eventually_lt_const (sub_lt_comm.mp hb)
  ⟨B, ((eventually_gt_atTop 0).and hr).mono fun _ h ↦
    (window_square (signal - poly frequency coefficient B) h.1).trans_lt h.2⟩

private lemma poly_bound (B : Finset ZeroZeta) (t : ℝ) :
    ‖poly frequency coefficient B t‖ ≤ ∑ ρ ∈ B, ‖coefficient ρ‖ :=
  (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun ρ _ ↦ by
    simp [wave, Complex.norm_exp])

private def clipped (n : ℕ) : BoundedContinuousFunction ℝ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x : ℝ ↦ min (x ^ 2) (n : ℝ)) ((continuous_id.pow 2).min continuous_const) n
    (fun x ↦ (Real.norm_of_nonneg (le_min (sq_nonneg x) (Nat.cast_nonneg n))).le.trans
      (min_le_right _ _))

private lemma clipped_nn (n : ℕ) (x : ℝ) : 0 ≤ clipped n x :=
  le_min (sq_nonneg x) (Nat.cast_nonneg n)

private lemma clipped_limit (n : ℕ) (ν : ProbabilityMeasure ℝ)
    (hw : Tendsto empirical atTop (𝓝 ν)) :
    Tendsto (fun T ↦ ∫ t, clipped n (signal t).re ∂(window T)) atTop
      (𝓝 (∫ x, clipped n x ∂ν)) :=
  (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hw (clipped n)).congr'
    (Eventually.of_forall fun T ↦ empirical_integral _ (clipped n).continuous T)

private lemma signal_sq (t : ℝ) : ‖signal t‖ ^ 2 = (signal t).re ^ 2 := by
  simp only [signal, Complex.ofReal_re, Complex.norm_real, Real.norm_eq_abs, sq_abs]

private lemma clipped_gap (B : Finset ZeroZeta) (n : ℕ)
    (hn : (2 * ∑ ρ ∈ B, ‖coefficient ρ‖) ^ 2 ≤ (n : ℝ)) (t : ℝ) :
    ‖signal t‖ ^ 2 - clipped n (signal t).re ≤
      4 * ‖signal t - poly frequency coefficient B t‖ ^ 2 :=
  let p := poly frequency coefficient B t
  have hb : ‖signal t‖ ^ 2 ≤ (n : ℝ) ∨ ‖signal t‖ ≤ 2 * ‖signal t - p‖ :=
    (le_total ‖signal t‖ (2 * ‖p‖)).imp
      (fun h ↦ ((sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr
        (h.trans (mul_le_mul_of_nonneg_left (poly_bound B t) zero_le_two))).trans hn)
      (fun h ↦ by linarith [norm_sub_norm_le (signal t) p])
  hb.elim (fun h ↦
      have eq : clipped n (signal t).re = ‖signal t‖ ^ 2 :=
        (min_eq_left ((signal_sq t).symm.le.trans h)).trans (signal_sq t).symm
      (sub_nonpos.mpr eq.ge).trans (by positivity))
    (fun h ↦ by
      nlinarith [clipped_nn n (signal t).re, (sq_le_sq₀ (norm_nonneg _)
        (show 0 ≤ 2 * ‖signal t - p‖ by positivity)).mpr h])

private lemma poly_continuous (B : Finset ZeroZeta) :
    Continuous (poly frequency coefficient B) :=
  continuous_finsetSum _ fun _ _ ↦ continuous_const.mul (by unfold wave; fun_prop)

private lemma poly_window_L2 (B : Finset ZeroZeta) (T : ℝ) :
    MemLp (poly frequency coefficient B) 2 (window T : Measure ℝ) :=
  MemLp.of_bound (poly_continuous B).aestronglyMeasurable _
    (Eventually.of_forall (poly_bound B))

private lemma clipped_upper (hc : Conditions) (ν : ProbabilityMeasure ℝ)
    (hw : Tendsto empirical atTop (𝓝 ν)) (n : ℕ) :
    (∫ x, clipped n x ∂ν) ≤ ∑' ρ, ‖coefficient ρ‖ ^ 2 :=
  le_of_tendsto_of_tendsto
    (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hw (clipped n))
    (signal_energy hc) ((eventually_gt_atTop 0).mono fun _ ht ↦
      (integral_mono ((clipped n).integrable _) (empirical_square ht).1
        (fun _ ↦ min_le_left _ _)).trans_eq (empirical_square ht).2)

private lemma gap_integral (B : Finset ZeroZeta) (n : ℕ)
    (hn : (2 * ∑ ρ ∈ B, ‖coefficient ρ‖) ^ 2 ≤ (n : ℝ)) {T : ℝ} (ht : 0 < T) :
    meanSquare signal 0 T - (∫ t, clipped n (signal t).re ∂(window T)) ≤
      4 * (∫ t, ‖signal t - poly frequency coefficient B t‖ ^ 2 ∂(window T)) :=
  have hq := window_l2 signal_localL2 ht
  have hi : Integrable (fun t ↦ clipped n (signal t).re) (window T : Measure ℝ) :=
    ((clipped n).integrable (empirical T : Measure ℝ)).comp_measurable measurable_real_signal
  calc
    _ = ∫ t, (‖signal t‖ ^ 2 - clipped n (signal t).re) ∂(window T) := by
      rw [integral_sub hq.norm.integrable_sq hi, window_square _ ht]
    _ ≤ ∫ t, 4 * ‖signal t - poly frequency coefficient B t‖ ^ 2 ∂(window T) :=
      integral_mono (hq.norm.integrable_sq.sub hi)
        ((hq.sub (poly_window_L2 B T)).norm.integrable_sq.const_mul 4)
        (clipped_gap B n hn)
    _ = _ := integral_const_mul _ _

private lemma clipped_moments (hc : Conditions) (ν : ProbabilityMeasure ℝ)
    (hw : Tendsto empirical atTop (𝓝 ν)) :
    Tendsto (fun n ↦ ∫ x, clipped n x ∂ν) atTop (𝓝 (∑' ρ, ‖coefficient ρ‖ ^ 2)) :=
  let S := ∑' ρ, ‖coefficient ρ‖ ^ 2
  tendsto_order.mpr ⟨fun a ha ↦
    let ⟨B, hb⟩ := small_residual hc (show 0 < (S - a) / 8 from
      div_pos (sub_pos.mpr ha) (by norm_num))
    let ⟨N, hn⟩ := exists_nat_gt ((2 * ∑ ρ ∈ B, ‖coefficient ρ‖) ^ 2)
    (eventually_ge_atTop N).mono fun n h ↦
      have bnd : S - (∫ x, clipped n x ∂ν) ≤ 4 * ((S - a) / 8) :=
        le_of_tendsto_of_tendsto ((signal_energy hc).sub (clipped_limit n ν hw))
          tendsto_const_nhds (((eventually_gt_atTop 0).and hb).mono fun _ hh ↦
            (gap_integral B n (hn.le.trans (Nat.cast_le.mpr h)) hh.1).trans
              (mul_le_mul_of_nonneg_left hh.2.le (by norm_num)))
      show a < ∫ x, clipped n x ∂ν from by linarith [show a < S from ha],
    fun _ ha ↦ Eventually.of_forall fun n ↦ (clipped_upper hc ν hw n).trans_lt ha⟩

/- Real polynomials in real parts of trigonometric sums are still finite
sums of exponentials. No rational independence of frequencies is required. -/
private inductive Trig : (ℝ → ℂ) → Prop where
  | atom (a : ℂ) (w : ℝ) : Trig (fun t ↦ a * wave w t)
  | add {f g : ℝ → ℂ} : Trig f → Trig g → Trig (fun t ↦ f t + g t)

private lemma trig_const (a : ℂ) : Trig (fun _ ↦ a) := by
  simpa [wave] using Trig.atom a 0

private lemma trig_mul {f g : ℝ → ℂ} (hf : Trig f) (hg : Trig g) :
    Trig (fun t ↦ f t * g t) := by
  induction hf with
  | atom a w =>
    induction hg with
    | atom b v => simpa only [wave, Complex.ofReal_add, add_mul, Complex.exp_add,
          mul_mul_mul_comm a b]
        using Trig.atom (a * b) (w + v)
    | add _ _ i j => simpa only [mul_add] using Trig.add i j
  | add _ _ i j => simpa only [add_mul] using Trig.add i j

private lemma trig_conj {f : ℝ → ℂ} (hf : Trig f) : Trig (fun t ↦ conj (f t)) := by
  induction hf with
  | atom a w => simpa only [map_mul, wave, ← Complex.exp_conj, Complex.conj_ofReal,
      Complex.conj_I, Complex.ofReal_neg, neg_mul, mul_neg] using Trig.atom (conj a) (-w)
  | add _ _ i j => simpa only [map_add] using Trig.add i j

private lemma trig_real {f : ℝ → ℂ} (hf : Trig f) : Trig (fun t ↦ ↑(f t).re) := by
  simpa only [Complex.re_eq_add_conj, div_eq_mul_inv] using
    trig_mul (Trig.add hf (trig_conj hf)) (trig_const (2 : ℂ)⁻¹)

private lemma trig_pow {f : ℝ → ℂ} (hf : Trig f) (n : ℕ) :
    Trig (fun t ↦ f t ^ n) :=
  Nat.rec (motive := fun m ↦ Trig (fun t ↦ f t ^ m))
    (by simpa using trig_const 1)
    (fun _ ih ↦ by simpa only [pow_succ] using trig_mul ih hf) n

private lemma trig_eval {f : ℝ → ℂ} (hf : Trig f) (p : Polynomial ℝ) :
    Trig (fun t ↦ ↑(p.eval (f t).re)) :=
  Polynomial.induction_on' (motive := fun q ↦ Trig (fun t ↦ ↑(q.eval (f t).re))) p
    (fun _ _ i j ↦ by
      simpa only [Polynomial.eval_add, Complex.ofReal_add] using Trig.add i j)
    (fun n a ↦ by
      simpa only [Polynomial.eval_monomial, Complex.ofReal_mul, Complex.ofReal_pow]
        using trig_mul (trig_const a) (trig_pow (trig_real hf) n))

private lemma trig_poly (B : Finset ZeroZeta) : Trig (poly frequency coefficient B) := by
  rw [show poly frequency coefficient B =
    ∑ ρ ∈ B, (fun t ↦ coefficient ρ * wave (frequency ρ) t) from
      funext fun _ ↦ by simp [poly, Finset.sum_apply]]
  exact Finset.sum_induction (s := B) (fun ρ t ↦ coefficient ρ * wave (frequency ρ) t)
      Trig (fun _ _ ↦ Trig.add) (trig_const 0) (fun _ _ ↦ Trig.atom _ _)

private lemma trig_integrable {f : ℝ → ℂ} (hf : Trig f) (T : ℝ) :
    Integrable f (window T : Measure ℝ) := by
  induction hf with
  | atom a w =>
    exact Integrable.of_bound (by unfold wave; fun_prop) ‖a‖
      (Eventually.of_forall fun _ ↦ by simp [wave, Complex.norm_exp])
  | add _ _ i j => exact i.add j

private lemma wave_average (w : ℝ) :
    ∃ z : ℂ, Tendsto (fun T ↦ ∫ t, wave w t ∂(window T)) atTop (𝓝 z) :=
  if h : w = 0 then
    ⟨1, tendsto_const_nhds.congr' (Eventually.of_forall fun _ ↦ by simp [h, wave])⟩
  else
    have ht : Tendsto (fun T : ℝ ↦ T - 0) atTop atTop :=
      tendsto_id.congr' (Eventually.of_forall fun T ↦ (sub_zero T).symm)
    ⟨0, (asymptotic_orthogonality (a := fun _ ↦ 0) (b := fun T ↦ T) ht h).congr'
      ((eventually_gt_atTop 0).mono fun T hT ↦ by
        simp [corr, window_eq hT, integral_smul_measure, ENNReal.toReal_ofReal hT.le,
          Complex.real_smul, wave, div_eq_inv_mul])⟩

private lemma trig_average {f : ℝ → ℂ} (hf : Trig f) :
    ∃ z : ℂ, Tendsto (fun T ↦ ∫ t, f t ∂(window T)) atTop (𝓝 z) := by
  induction hf with
  | atom a w =>
    exact let ⟨z, hz⟩ := wave_average w
          ⟨a * z, (hz.const_mul a).congr' (Eventually.of_forall fun _ ↦
            (integral_const_mul _ _).symm)⟩
  | add h k i j =>
    exact let ⟨z, hz⟩ := i
          let ⟨v, hv⟩ := j
          ⟨z + v, (hz.add hv).congr' (Eventually.of_forall fun _ ↦
            (integral_add (trig_integrable h _) (trig_integrable k _)).symm)⟩

private lemma polynomial_average (B : Finset ZeroZeta) (p : Polynomial ℝ) :
    ∃ z : ℝ, Tendsto
      (fun T ↦ ∫ t, p.eval (poly frequency coefficient B t).re ∂(window T)) atTop (𝓝 z) :=
  let ⟨z, hz⟩ := trig_average (trig_eval (trig_poly B) p)
  ⟨z.re, (Complex.continuous_re.continuousAt.tendsto.comp hz).congr'
    (Eventually.of_forall fun _ ↦ by simp only [Function.comp_apply, integral_complex_ofReal,
      Complex.ofReal_re])⟩

private lemma first_le_second {T : ℝ} {g : ℝ → ℂ} (hg : MemLp g 2 (window T : Measure ℝ)) :
    (∫ t, ‖g t‖ ∂(window T)) ≤ √(∫ t, ‖g t‖ ^ 2 ∂(window T)) :=
  have h₂ : ENNReal.ofReal 2 = 2 := by norm_num
  have h := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
    (h₂.symm ▸ hg) (memLp_const (1 : ℂ))
  by simpa [Real.rpow_two, Real.sqrt_eq_rpow] using h

private lemma test_gap (B : Finset ZeroZeta) (p : Polynomial ℝ) (f : ℝ → ℝ) {L : ℝ≥0}
    (hb : ∃ C, ∀ x y, dist (f x) (f y) ≤ C) (hl : LipschitzWith L f)
    {δ : ℝ} (hd : 0 < δ)
    (hp : ∀ t, |p.eval (poly frequency coefficient B t).re -
      f (poly frequency coefficient B t).re| < δ)
    {T : ℝ} (hT : 0 < T)
    (he : (∫ t, ‖signal t - poly frequency coefficient B t‖ ^ 2 ∂(window T)) < δ ^ 2) :
    dist (∫ x, f x ∂(empirical T))
      (∫ t, p.eval (poly frequency coefficient B t).re ∂(window T)) ≤ (↑L + 1) * δ :=
  let P := poly frequency coefficient B
  let F : BoundedContinuousFunction ℝ ℝ := ⟨⟨f, hl.continuous⟩, hb⟩
  let d (t : ℝ) := f (signal t).re - p.eval (P t).re
  have hd' : ∀ t, ‖d t‖ ≤ ↑L * ‖signal t - P t‖ + δ :=
    fun t ↦
      have h₁ := (hl.dist_le_mul (signal t).re (P t).re).trans
        (mul_le_mul_of_nonneg_left (show dist (signal t).re (P t).re ≤ ‖signal t - P t‖ from
          (Real.dist_eq _ _).trans_le (Complex.abs_re_le_norm (signal t - P t))) L.coe_nonneg)
      have h₂ : dist (f (P t).re) (p.eval (P t).re) ≤ δ :=
        (dist_comm _ _).trans_le ((Real.dist_eq _ _).trans_le (hp t).le)
      (dist_eq_norm _ _).symm.le.trans
        ((dist_triangle _ _ _).trans (add_le_add h₁ h₂))
  have hi : Integrable (fun t ↦ f (signal t).re) (window T : Measure ℝ) :=
    (F.integrable (empirical T : Measure ℝ)).comp_measurable measurable_real_signal
  have hj : Integrable (fun t ↦ p.eval (P t).re) (window T : Measure ℝ) :=
    (trig_integrable (trig_eval (trig_poly B) p) T).re
  have hr := (window_l2 signal_localL2 hT).sub (poly_window_L2 B T)
  have hr' : Integrable (fun t ↦ (L : ℝ) * ‖signal t - P t‖) (window T : Measure ℝ) :=
    (hr.integrable (by norm_num)).norm.const_mul (L : ℝ)
  have hs : (∫ t, ‖signal t - P t‖ ∂(window T)) ≤ δ :=
    (first_le_second hr).trans ((Real.sqrt_le_sqrt he.le).trans_eq (Real.sqrt_sq hd.le))
  calc
    _ = ‖∫ t, d t ∂(window T)‖ := by
      rw [empirical_integral _ hl.continuous, dist_eq_norm, ← integral_sub hi hj]
    _ ≤ ∫ t, ‖d t‖ ∂(window T) := norm_integral_le_integral_norm _
    _ ≤ ∫ t, ((L : ℝ) * ‖signal t - P t‖ + δ) ∂(window T) :=
      integral_mono (hi.sub hj).norm (hr'.add (integrable_const δ)) hd'
    _ = (L : ℝ) * (∫ t, ‖signal t - P t‖ ∂(window T)) + δ := by
      simp [integral_add hr' (integrable_const δ), integral_const_mul]
    _ ≤ _ := by simpa only [add_mul, one_mul] using
      add_le_add_left (mul_le_mul_of_nonneg_left hs L.coe_nonneg) δ

private lemma test_cauchy (hc : Conditions) (f : ℝ → ℝ)
    (hb : ∃ C, ∀ x y, dist (f x) (f y) ≤ C) (hl : ∃ L, LipschitzWith L f) :
    CauchySeq (fun T : ℝ ↦ ∫ x, f x ∂(empirical T)) :=
  let ⟨L, hL⟩ := hl
  Metric.cauchySeq_iff.mpr fun ε he ↦
    let δ := ε / 4 / ((L : ℝ) + 1)
    have hd : 0 < δ := by positivity
    have hd' : ((L : ℝ) + 1) * δ = ε / 4 :=
      mul_div_cancel₀ _ (by positivity)
    let ⟨B, hB⟩ := small_residual hc (pow_pos hd 2)
    let R := ∑ ρ ∈ B, ‖coefficient ρ‖
    let ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn (-R) R f
      hL.continuous.continuousOn δ hd
    have hh := fun t ↦ hp _ (abs_le.mp
      ((Complex.abs_re_le_norm _).trans (poly_bound B t)))
    let ⟨z, hz⟩ := polynomial_average B p
    have hu : ∀ᶠ T in atTop, dist (∫ x, f x ∂(empirical T)) z < ε / 2 :=
      (((eventually_gt_atTop 0).and hB).and
        (Metric.tendsto_nhds.mp hz (ε / 4) (by positivity))).mono fun T h ↦
        have a := (test_gap B p f hb hL hd hh h.1.1 h.1.2).trans_eq hd'
        (dist_triangle _ _ _).trans_lt
          ((add_lt_add_of_le_of_lt a h.2).trans_eq (by ring))
    let ⟨N, hN⟩ := eventually_atTop.1 hu
    ⟨N, fun m hm n hn ↦
      (dist_triangle _ z _).trans_lt ((add_lt_add (hN m hm)
        ((dist_comm _ _).trans_lt (hN n hn))).trans_eq (by ring))⟩

private lemma same_moment (hc : Conditions) (ν : ProbabilityMeasure ℝ)
    (hw : Tendsto empirical atTop (𝓝 ν)) :
    Integrable (fun x : ℝ ↦ x ^ 2) (ν : Measure ℝ) ∧
      (∫ x : ℝ, x ^ 2 ∂ν) = ∑' ρ, ‖coefficient ρ‖ ^ 2 :=
  let S := ∑' ρ, ‖coefficient ρ‖ ^ 2
  have hm : Tendsto (fun n ↦ ∫⁻ x, ENNReal.ofReal (clipped n x) ∂ν) atTop
      (𝓝 (∫⁻ x : ℝ, ENNReal.ofReal (x ^ 2) ∂ν)) :=
    lintegral_tendsto_of_tendsto_of_monotone
      (fun n ↦ (clipped n).continuous.measurable.ennreal_ofReal.aemeasurable)
      (Eventually.of_forall fun _ _ _ h ↦
        ENNReal.ofReal_le_ofReal (min_le_min_left _ (Nat.cast_le.mpr h)))
      (Eventually.of_forall fun x ↦ ENNReal.tendsto_ofReal <|
        tendsto_const_nhds.congr' ((tendsto_natCast_atTop_atTop.eventually
          (eventually_ge_atTop (x ^ 2))).mono fun _ h ↦ (min_eq_left h).symm))
  have hlim : (∫⁻ x : ℝ, ENNReal.ofReal (x ^ 2) ∂ν) = ENNReal.ofReal S :=
    tendsto_nhds_unique hm ((ENNReal.tendsto_ofReal (clipped_moments hc ν hw)).congr'
      (Eventually.of_forall fun n ↦ ofReal_integral_eq_lintegral_ofReal
        ((clipped n).integrable _) (Eventually.of_forall (clipped_nn n))))
  have hnn : 0 ≤ᵐ[(ν : Measure ℝ)] (fun x : ℝ ↦ x ^ 2) :=
    Eventually.of_forall fun _ ↦ sq_nonneg _
  have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ x ^ 2) (ν : Measure ℝ) :=
    (continuous_id.pow 2).aestronglyMeasurable
  ⟨⟨hmeas, (hasFiniteIntegral_iff_ofReal hnn).mpr (hlim.trans_lt ENNReal.ofReal_lt_top)⟩,
    (integral_eq_lintegral_of_nonneg_ae hnn hmeas).trans
      ((congrArg ENNReal.toReal hlim).trans
        (ENNReal.toReal_ofReal (tsum_nonneg fun _ ↦ sq_nonneg _)))⟩

/-- Section 5, first assertion. The full real-parameter laws converge weakly and
the limit retains the entire second moment. -/
theorem squarefree_distribution (hc : Conditions) :
    ∃ ν : ProbabilityMeasure ℝ, Tendsto empirical atTop (𝓝 ν) ∧
      Integrable (fun x : ℝ ↦ x ^ 2) (ν : Measure ℝ) ∧
      (∫ x : ℝ, x ^ 2 ∂ν) = ∑' ρ, ‖coefficient ρ‖ ^ 2 :=
  let ⟨ν, _, hu, hv⟩ := cluster_law hc
  have hw : Tendsto empirical atTop (𝓝 ν) :=
    tendsto_iff_forall_lipschitz_integral_tendsto.mpr fun f hb hl ↦
      tendsto_nhds_of_cauchySeq_of_subseq (test_cauchy hc f hb hl) hu
        (tendsto_iff_forall_lipschitz_integral_tendsto.mp hv f hb hl)
  ⟨ν, hw, same_moment hc ν hw⟩


section Pointwise

open Set Metric Bornology Asymptotics
open scoped FourierTransform

/- We use the same two lines as in the mean-square proof. With 1/256 in the
subpower estimate we obtain 111/128 in place of 3/4. In particular the left
integral may be bounded by exp(9 T / 64 - t / 8) for a kernel of width exp(-T). -/
namespace Fine

private lemma log_right (rh : RiemannHypothesis) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, s.re ∈ Icc (9 / 16) (7 / 8) →
      |Real.log ‖riemannZeta s‖| ≤ C + 1 / 256 * logHeight s.im := by
  obtain ⟨K,hK,h⟩ := subpower rh (by norm_num : (0 : ℝ) < 1 / 16)
    (by norm_num : (0 : ℝ) < 1 / 256)
  have hp := zero_lt_one.trans_le hK
  refine ⟨Real.log (9 * K),Real.log_nonneg (by linarith),fun s hs ↦ ?_⟩
  obtain ⟨hu,hv⟩ := h s ⟨by linarith [hs.1],by linarith [hs.2]⟩
  obtain ⟨h₁,h₂⟩ := zeta_ratio_bounds hs
  have hn := nonzero_strip rh (show s.re ∈ Ioo (0 : ℝ) 1 from
    ⟨by linarith [hs.1],by linarith [hs.2]⟩) (by linarith [hs.1])
  have ha : ‖riemannZeta s‖ ≤ 9 * K * (1 + |s.im|) ^ (1 / 256 : ℝ) := by
    rw [mul_assoc]
    exact h₁.trans (mul_le_mul_of_nonneg_left hu (by norm_num))
  have hb : 1 ≤ 9 * K * (1 + |s.im|) ^ (1 / 256 : ℝ) * ‖riemannZeta s‖ := by
    refine hv.trans ?_
    exact (mul_le_mul_of_nonneg_left h₂ (by positivity)).trans_eq (by ring)
  have hi := Real.log_le_log (norm_pos_iff.mpr hn) ha
  have hj := Real.log_le_log zero_lt_one hb
  rw [Real.log_one,Real.log_mul (by positivity) (norm_ne_zero_iff.mpr hn)] at hj
  rw [Real.log_mul (by positivity) (by positivity),Real.log_rpow (by positivity)] at hi hj
  rw [logHeight,abs_le]
  exact ⟨by linarith,hi⟩

private lemma log_sides (rh : RiemannHypothesis) :
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ s : ℂ, s.re ∈ Icc (1 / 8) (7 / 16) →
        |Real.log ‖riemannZeta s‖ - (1 / 2 - s.re) * logHeight s.im| ≤
          C + 1 / 256 * logHeight s.im) ∧
      (∀ s : ℂ, s.re ∈ Icc (9 / 16) (7 / 8) →
        |Real.log ‖riemannZeta s‖| ≤ C + 1 / 256 * logHeight s.im) := by
  obtain ⟨C,hC,h⟩ := log_right rh
  obtain ⟨D,hD,g⟩ := gammaR_bounds
  refine ⟨C + D,by positivity,fun s hs ↦ ?_,fun s hs ↦ (h s hs).trans (by linarith)⟩
  have hi := h (1 - s) (by rw [Complex.sub_re,Complex.one_re]; constructor <;>
    linarith [hs.1,hs.2])
  have hu := abs_le.mp (g s hs)
  rw [Complex.sub_im,Complex.one_im,zero_sub,show logHeight (-s.im) = logHeight s.im by
    simp [logHeight]] at hi
  rw [functional_log rh hs,abs_le]
  constructor <;> linarith [(abs_le.mp hi).1,(abs_le.mp hi).2,hu.1,hu.2]

private lemma log_quotient (rh : RiemannHypothesis) :
    ∃ C : ℝ, ∀ s : ℂ, s.re = 1 / 8 ∨ s.re ∈ Icc (3 / 8) (7 / 16) →
      Real.log ‖riemannZeta s‖ - Real.log ‖riemannZeta (2 * s)‖ ≤
        C + 17 / 128 * logHeight s.im := by
  obtain ⟨C,_,hl,hr⟩ := log_sides rh
  refine ⟨2 * C + Real.log 2, fun s hs ↦ ?_⟩
  have hw : s.re ∈ Icc (1 / 8) (7 / 16) := by
    rcases hs with h | h
    · rw [h]; constructor <;> norm_num
    · exact ⟨by linarith [h.1], h.2⟩
  have hu := (abs_le.mp (hl s hw)).2
  have hp := logHeight_nonneg s.im
  have hq := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
  obtain ⟨he,hf⟩ := log_double s.im
  have h₁ : (2 * s).im = 2 * s.im := by simp
  have h₂ : (2 * s).re = 2 * s.re := by simp
  rcases hs with hs | hs
  · have hv := (abs_le.mp (hl (2 * s) (by rw [h₂,hs]; constructor <;> norm_num))).1
    rw [h₁,h₂,hs] at hv
    rw [hs] at hu
    linarith
  · have hv := (abs_le.mp (hr (2 * s) (by rw [h₂]; constructor <;> linarith [hs.1,hs.2]))).1
    rw [h₁] at hv
    linarith [mul_le_mul_of_nonneg_right hs.1 hp]

private lemma side_quotient (rh : RiemannHypothesis) {C : ℝ}
    {s : ℂ} (hs : s.re = 1 / 8 ∨ s.re ∈ Icc (3 / 8) (7 / 16))
    (h : Real.log ‖riemannZeta s‖ - Real.log ‖riemannZeta (2 * s)‖ ≤
      C + 17 / 128 * logHeight s.im) :
    ‖analyticSquare s‖ ≤
      (9 * Real.exp C + 9 * ‖(riemannZeta 2)⁻¹‖) * (1 + |s.im|) ^ (-(111 / 128 : ℝ)) := by
  have hu : 1 / 8 ≤ s.re ∧ s.re ≤ 7 / 16 := by
    rcases hs with h | h
    · rw [h]; constructor <;> norm_num
    · exact ⟨by linarith [h.1],h.2⟩
  have h₂ : (2 * s).re = 2 * s.re := by simp
  have h₀ : s ≠ 0 := fun e ↦ by norm_num [e] at hu
  have h₁ : s ≠ 1 := fun e ↦ by norm_num [e] at hu
  have ht : 2 * s ≠ 1 := fun e ↦ by
    rw [e,Complex.one_re] at h₂
    linarith [hu.2]
  have ha := nonzero_strip rh (show s.re ∈ Ioo (0 : ℝ) 1 from
    ⟨by linarith [hu.1],by linarith [hu.2]⟩) (by linarith [hu.2])
  have hb := nonzero_strip rh (show (2 * s).re ∈ Ioo (0 : ℝ) 1 from
    ⟨by linarith [hu.1],by linarith [hu.2]⟩) (by
      rcases hs with h | h
      · linarith
      · linarith [h.1])
  let H := 1 + |s.im|
  have hp : 0 < H := by unfold H; positivity
  have hq : 1 ≤ H := le_add_of_nonneg_right (abs_nonneg _)
  have he : ‖riemannZeta s‖ / ‖riemannZeta (2 * s)‖ ≤ Real.exp C * H ^ (17 / 128 : ℝ) := by
    rw [Real.rpow_def_of_pos hp,mul_comm (Real.log _),← Real.exp_add,← Real.log_le_iff_le_exp
      (div_pos (norm_pos_iff.mpr ha) (norm_pos_iff.mpr hb)),
      Real.log_div (norm_ne_zero_iff.mpr ha) (norm_ne_zero_iff.mpr hb)]
    exact h
  have hi : H ≤ 9 * ‖s‖ := by
    unfold H
    linarith [hu.1,Complex.abs_im_le_norm s,Complex.re_le_norm s]
  have hj : H ≤ 9 * ‖s - 1‖ := by
    unfold H
    have hx := Complex.re_le_norm (1 - s)
    have hy := Complex.abs_im_le_norm (s - 1)
    rw [Complex.sub_re,Complex.one_re,norm_sub_rev] at hx
    rw [Complex.sub_im,Complex.one_im,sub_zero] at hy
    linarith [hu.2]
  have hk : H ^ (17 / 128 : ℝ) / H = H ^ (-(111 / 128 : ℝ)) := by
    rw [← Real.rpow_sub_one hp.ne' (17 / 128)]
    norm_num
  rw [analyticSquare_eq h₀ h₁ ht hb,corrected,add_mul]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · rw [transform,norm_div,norm_mul,mul_comm ‖s‖,← div_div]
    calc
      _ ≤ (Real.exp C * H ^ (17 / 128 : ℝ)) / (H / 9) :=
        div_le_div₀ (by positivity) he (by positivity) ((div_le_iff₀' (by norm_num)).mpr hi)
      _ = 9 * Real.exp C * H ^ (-(111 / 128 : ℝ)) := by rw [← hk]; field_simp
  · rw [norm_div]
    calc
      _ ≤ (‖(riemannZeta 2)⁻¹‖ * H ^ (17 / 128 : ℝ)) / (H / 9) :=
        div_le_div₀ (by positivity) (le_mul_of_one_le_right (norm_nonneg _)
          (Real.one_le_rpow hq (by norm_num))) (by positivity) ((div_le_iff₀' (by norm_num)).mpr hj)
      _ = 9 * ‖(riemannZeta 2)⁻¹‖ * H ^ (-(111 / 128 : ℝ)) := by rw [← hk]; field_simp

private lemma strengthened (rh : RiemannHypothesis) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, z.re = leftLine →
      ‖zetaValue z‖ ≤ C * (1 + |z.im|) ^ (-(111 / 128 : ℝ)) := by
  obtain ⟨C,h⟩ := log_quotient rh
  refine ⟨9 * Real.exp C + 9 * ‖(riemannZeta 2)⁻¹‖,by positivity,fun z hz ↦ ?_⟩
  have hs := side_coordinates (Or.inl hz)
  refine (side_quotient rh hs (h _ hs)).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  apply Real.rpow_le_rpow_of_nonpos (by positivity) _ (by norm_num)
  rw [spectral_im,abs_mul,abs_of_pos (by positivity : 0 < 2 * Real.pi)]
  exact add_le_add (le_refl _) (le_mul_of_one_le_left (abs_nonneg _) (by linarith [Real.pi_gt_three]))

end Fine

private lemma support_upper (ν : ProbabilityMeasure ℝ) (hw : Tendsto empirical atTop (𝓝 ν))
    (τ A : ℝ) (ha : ∀ᶠ t in atTop, τ * (signal t).re ≤ A) :
    ∀ x ∈ (ν : Measure ℝ).support, τ * x ≤ A :=
  let ⟨M, hM⟩ := eventually_atTop.1 ha
  let G := {x : ℝ | A < τ * x}
  have ho : IsOpen G := isOpen_lt continuous_const (continuous_const.mul continuous_id)
  have bound (T : ℝ) (ht : 0 < T) :
      (empirical T : Measure ℝ) G ≤ ENNReal.ofReal (M / T) :=
    have hs : (fun t ↦ (signal t).re) ⁻¹' G ∩ Ioc 0 T ⊆ Ioc 0 M :=
      fun t h ↦ ⟨h.2.1, le_of_not_gt fun he ↦ (hM t he.le).not_gt h.1⟩
    by
      simpa only [empirical, ProbabilityMeasure.toMeasure_map, Measure.map_apply
          measurable_real_signal ho.measurableSet, window_eq ht, Measure.smul_apply,
          Measure.restrict_apply (measurable_real_signal ho.measurableSet),
          smul_eq_mul, Real.volume_Ioc, sub_zero, ENNReal.ofReal_div_of_pos ht, ENNReal.div_eq_inv_mul]
        using mul_le_mul_right (measure_mono (μ := volume) hs) (ENNReal.ofReal T)⁻¹
  have hz : Tendsto (fun T ↦ ENNReal.ofReal (M / T)) atTop (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero, id_eq] using ENNReal.tendsto_ofReal
      ((tendsto_const_nhds (x := M)).div_atTop (tendsto_id (α := ℝ)))
  have hv := (ProbabilityMeasure.le_liminf_measure_open_of_tendsto hw ho).trans
    ((liminf_le_limsup).trans ((limsup_le_limsup ((eventually_gt_atTop 0).mono bound)).trans_eq
      hz.limsup_eq))
  fun x hx ↦ le_of_not_gt fun h ↦ hv.not_gt
    ((Measure.mem_support_iff_forall x).mp hx G (ho.mem_nhds h))

variable {μ : Measure ℝ} {T t : ℝ}

private lemma rapid_fraction (hr : Rapid μ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ T : ℝ, 1 ≤ T → ∀ z : ℂ, z.re ∈ Icc leftLine rightLine →
      ‖multiplier μ T (spectralPoint z)‖ * (1 + |z.im|) ^ (9 / 64 : ℝ)
        ≤ D * Real.exp (T * (9 / 64)) :=
  let ⟨C,hC,h⟩ := hr 0
  let ⟨B,_,b⟩ := hr 1
  let D := max C B
  have hd : 0 ≤ D := hC.trans (le_max_left _ _)
  ⟨D, hd, fun T ht z hz ↦
    let m := ‖multiplier μ T (spectralPoint z)‖
    let H := 1 + |z.im|
    have hp : 0 < H := add_pos_of_pos_of_nonneg zero_lt_one (abs_nonneg _)
    have he := Real.exp_pos T
    have h₀ : m ≤ D := (show m ≤ C by simpa [m] using h T ht z hz).trans (le_max_left _ _)
    have h₁ : m * H ≤ D * Real.exp T :=
      (show m * H ≤ B * Real.exp T by simpa [m,H] using b T ht z hz).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) he.le)
    have hw : m * H ^ (9 / 64 : ℝ) ≤ D * (Real.exp T) ^ (9 / 64 : ℝ) :=
      (le_total H (Real.exp T)).elim
        (fun hle ↦ mul_le_mul h₀
          (Real.rpow_le_rpow hp.le hle (by norm_num))
          (Real.rpow_nonneg hp.le _) hd)
        (fun hle ↦
          have eq (x : ℝ) (hx : 0 < x) : x ^ (9 / 64 : ℝ) * x ^ (55 / 64 : ℝ) = x := by
            rw [← Real.rpow_add hx, show (9 / 64 : ℝ) + 55 / 64 = 1 by norm_num, Real.rpow_one]
          (mul_le_mul_iff_left₀ (Real.rpow_pos_of_pos he (55 / 64))).mp
            ((mul_le_mul_of_nonneg_left (Real.rpow_le_rpow he.le hle (by norm_num))
              (by positivity : 0 ≤ m * H ^ (9 / 64 : ℝ))).trans
              (by simpa only [mul_assoc, eq _ he, eq _ hp] using h₁)))
    hw.trans_eq (congrArg (D * ·) (Real.exp_mul _ _).symm)⟩

private lemma rapidly_summable (hc : Conditions) (hr : Rapid μ) :
    ∀ᶠ T in atTop, Summable (fun ρ : ZeroZeta ↦ coefficient ρ * multiplier μ T (ρ.val / 2)) :=
  let ⟨L,hL,h⟩ := rapid_first hc.1 hr
  h.mono fun T ht ↦
    ((hc.2.2.add (summable_zero_weight hc.1)).mul_left (L * Real.exp T)).of_norm_bounded
      fun ρ ↦
        have hp : 0 ≤ L * Real.exp T := mul_nonneg (zero_le_one.trans hL) (Real.exp_pos _).le
        have hn : ‖2 - ρ.val‖ ≤ 2 + |ρ.val.im| :=
          (Complex.norm_le_abs_re_add_abs_im _).trans (by
            norm_num [Complex.sub_re, Complex.sub_im, critical hc.1, abs_of_nonneg])
        have hh : 0 < ‖2 - ρ.val‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (fun he ↦
          absurd ((congrArg Complex.re he).trans (critical hc.1 ρ)) (by norm_num)))
        have hk : ‖multiplier μ T (ρ.val / 2)‖ ≤ L * Real.exp T * zeroWeight ρ :=
          (le_div_iff₀ hh).mpr
            ((mul_le_mul_of_nonneg_left hn (norm_nonneg _)).trans
              ((div_le_iff₀ (Real.exp_pos _)).mp (by simpa [mul_div_assoc] using ht ρ)))
        (norm_mul _ _).le.trans ((mul_le_mul_of_nonneg_left hk (norm_nonneg _)).trans
          ((mul_left_comm _ _ _).le.trans (mul_le_mul_of_nonneg_left
            (by nlinarith [sq_nonneg (‖coefficient ρ‖ - zeroWeight ρ),
              sq_nonneg ‖coefficient ρ‖, sq_nonneg (zeroWeight ρ)]) hp)))

private lemma phase_summable {c : ZeroZeta → ℂ} (hs : Summable c) (t : ℝ) :
    Summable (fun ρ ↦ c ρ * wave (frequency ρ) t) :=
  hs.norm.of_norm_bounded fun ρ ↦ by simp [wave, Complex.norm_exp]

private def seriesValue (c : ZeroZeta → ℂ) (t : ℝ) : ℂ :=
  ∑' ρ, c ρ * wave (frequency ρ) t

private lemma shifted_edges (hc : Conditions) (hr : Rapid μ) (ht : 1 ≤ T) (hu : 0 < t) :
    EdgeDecay spectralPole (shiftIntegrand (spectrum μ T) t) leftLine rightLine :=
  let ⟨n,C,hC,y,hy,h⟩ := selected_heights hc.1 hc.2.1
  let ⟨M,_,hb⟩ := rapid_absorb hr ht n hC
  let K := Real.exp (2 * Real.pi * t * rightLine)
  let B : ℕ → ℝ := fun k ↦ M / (1 + y k) ^ 2
  have hB : Tendsto B atTop (𝓝 0) := inv_sq_limit M hy
  ⟨y, fun k ↦ K * B k, hy, by simpa using hB.const_mul K, fun k ↦
    ⟨(h k).1,(h k).2.1,fun x hx ↦
      have hw (v : ℝ) (hv : |v| = y k) :
          ‖shiftIntegrand (spectrum μ T) t (x + v * Complex.I)‖ ≤ K * B k :=
        have h₁ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx.2
          (by positivity : 0 ≤ 2 * Real.pi * t))
        let z := (x : ℂ) + v * Complex.I
        have hz : z.re ∈ Icc leftLine rightLine := by simpa [z] using hx
        have hi : |z.im| = y k := by simpa [z] using hv
        have hw' : ‖spectrum μ T z‖ ≤ B k := by
          simpa only [hi,B] using hb _ hz ((h k).2.2 _ hz hi)
        (shift_norm _ _ _ _).le.trans (mul_le_mul h₁ hw' (norm_nonneg _) (Real.exp_pos _).le)
      ⟨hw _ (abs_of_pos (h k).1), hw _ ((abs_neg _).trans (abs_of_pos (h k).1))⟩⟩⟩

private lemma spectral_phase (rh : RiemannHypothesis) (ρ : ZeroZeta) (t : ℝ) :
    Complex.exp (↑(2 * Real.pi * t) * spectralPole ρ) = wave (frequency ρ) t :=
  have he : ρ.val / 2 - 1 / 4 = (↑(frequency ρ) : ℂ) * Complex.I :=
    Complex.ext (by norm_num [Complex.div_ofNat_re, critical rh, Complex.sub_re])
      (by norm_num [Complex.div_ofNat_im, frequency, Complex.sub_im])
  congrArg Complex.exp (show ↑(2 * Real.pi * t) * spectralPole ρ =
      (↑(frequency ρ) : ℂ) * Complex.I * ↑t by
    rw [spectralPole, he, Complex.ofReal_mul, mul_comm, div_mul_eq_mul_div,
      mul_left_comm _ _ (↑t : ℂ), mul_div_cancel_left₀ _ tau_ne])

private lemma shifted_residue [IsProbabilityMeasure μ] (hc : Conditions)
    (hm : ∀ᵐ v ∂μ, v ∈ Icc (0 : ℝ) 1) (ht : 0 ≤ T) (t : ℝ) (ρ : ZeroZeta) :
    Tendsto (fun z ↦ (z - spectralPole ρ) * shiftIntegrand (spectrum μ T) t z)
      (𝓝[≠] (spectralPole ρ))
      (𝓝 (coefficient ρ * multiplier μ T (ρ.val / 2) * wave (frequency ρ) t /
        ↑(2 * Real.pi))) :=
  have hf : Continuous (fun z : ℂ ↦ Complex.exp (↑(2 * Real.pi * t) * z)) := by fun_prop
  have h := (spectrum_residue hc hm ht ρ).mul
    (hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  by simpa only [shiftIntegrand, spectral_phase hc.1, div_mul_eq_mul_div, @mul_assoc ℂ _,
      mul_comm (spectrum μ T _)] using h

variable [IsProbabilityMeasure μ]

private lemma right_inverse [NullSingletonClass μ] (rh : RiemannHypothesis)
    (hm : ∀ᵐ v ∂μ, v ∈ Icc (0 : ℝ) 1) (hr : Rapid μ) (ht : 1 ≤ T) (hu : 0 < t) :
    Integrable (vertical (shiftIntegrand (spectrum μ T) t) rightLine) ∧
      (∫ y, vertical (shiftIntegrand (spectrum μ T) t) rightLine y) = forwardSmooth μ T t :=
  have hs := strip_decay_of_growth rh hm hr (positive_strip_growth rh) ht
    (a := rightLine) ⟨right_pos, le_rfl⟩
  have hd : 1 < 1 / 4 + 2 * Real.pi * rightLine := by
    rw [rightLine, mul_div_cancel₀ _ (by positivity)]
    norm_num
  have hi := inverse_on_strip rh hm (zero_le_one.trans ht) right_pos le_rfl hd hs
  ⟨shift_integrable _ hs.1, by
    rw [shift_inverse, hi, weightedSignal, bilateral_pos hm (zero_le_one.trans ht) hu,
      mul_left_comm, neg_mul, Real.exp_neg, Complex.ofReal_inv, mul_inv_cancel₀
      (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'), mul_one]⟩

omit [IsProbabilityMeasure μ] in
private lemma left_majorant (rh : RiemannHypothesis) (hr : Rapid μ) :
    ∃ g : ℝ → ℝ, Integrable g ∧ ∀ T : ℝ, 1 ≤ T → ∀ t y : ℝ,
      ‖vertical (shiftIntegrand (spectrum μ T) t) leftLine y‖ ≤
        Real.exp (T * (9 / 64) - t / 8) * g y :=
  let ⟨C,hC,h⟩ := Fine.strengthened rh
  let ⟨D,_,b⟩ := rapid_fraction hr
  let g := fun y : ℝ ↦ C * D * (1 + |y|) ^ (-(129 / 128 : ℝ))
  have hg : Integrable g := by
    simpa only [Real.norm_eq_abs, g] using!
      (integrable_one_add_norm (μ := (volume : Measure ℝ)) (r := 129 / 128)
        (by norm_num)).const_mul (C * D)
  ⟨g, hg, fun T ht t y ↦
    let z : ℂ := leftLine + y * Complex.I
    let H : ℝ := 1 + |y|
    let M := ‖multiplier μ T (spectralPoint z)‖
    have hp : 0 < H := by positivity
    have hz : z.re = leftLine := by simp [z]
    have hy : z.im = y := by simp [z]
    have ha : ‖zetaValue z‖ ≤ C * H ^ (-(111 / 128 : ℝ)) :=
      by simpa only [hy] using h z hz
    have hb : M * H ^ (9 / 64 : ℝ) ≤ D * Real.exp (T * (9 / 64)) :=
      by simpa only [hy] using b T ht z ⟨hz.ge, hz.le.trans (left_neg.trans right_pos).le⟩
    have he : 2 * Real.pi * t * leftLine = -t / 8 := by
      rw [leftLine, mul_right_comm, mul_div_cancel₀ _ (by positivity)]
      ring
    calc
      _ = Real.exp (-t / 8) * (‖zetaValue z‖ * M) := by
        rw [vertical, shift_norm, he, spectrum, norm_mul]
        rfl
      _ ≤ Real.exp (-t / 8) * (C * H ^ (-(111 / 128 : ℝ)) * M) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ha (norm_nonneg _))
          (Real.exp_pos _).le
      _ = Real.exp (-t / 8) * (C * H ^ (-(129 / 128 : ℝ))) * (M * H ^ (9 / 64 : ℝ)) := by
        rw [show -(111 / 128 : ℝ) = -(129 / 128 : ℝ) + 9 / 64 by norm_num,
          Real.rpow_add hp]
        ring
      _ ≤ Real.exp (-t / 8) * (C * H ^ (-(129 / 128 : ℝ))) * (D * Real.exp (T * (9 / 64))) :=
        mul_le_mul_of_nonneg_left hb (by positivity)
      _ = _ := by
        rw [sub_eq_add_neg, Real.exp_add, ← neg_div 8 t]
        dsimp only [g, H]
        ring⟩

private lemma shifted_pointwise [NullSingletonClass μ] (hc : Conditions)
    (hm : ∀ᵐ v ∂μ, v ∈ Icc (0 : ℝ) 1) (hr : Rapid μ) (ht : 1 ≤ T) (hu : 0 < t)
    (hs : Summable (fun ρ : ZeroZeta ↦ coefficient ρ * multiplier μ T (ρ.val / 2)))
    (hl : Integrable (vertical (shiftIntegrand (spectrum μ T) t) leftLine)) :
    forwardSmooth μ T t -
      seriesValue (fun ρ ↦ coefficient ρ * multiplier μ T (ρ.val / 2)) t =
        ∫ y, vertical (shiftIntegrand (spectrum μ T) t) leftLine y :=
  have hp (ρ : ZeroZeta) : (spectralPole ρ).re ∈ Ioo leftLine rightLine :=
    (pole_re hc.1 ρ).symm ▸ (show 0 ∈ Ioo leftLine rightLine from ⟨left_neg, right_pos⟩)
  have h := right_inverse hc.1 hm hr ht hu
  have hv := shift_across_poles _ ((phase_summable hs t).div_const (↑(2 * Real.pi) : ℂ))
    (left_neg.trans right_pos).le injective_pole hp (finite_poles hc.1)
    (F := shiftIntegrand (spectrum μ T) t) (fun z hz hn ↦
      (show DifferentiableAt ℂ (fun w ↦ Complex.exp (↑(2 * Real.pi * t) * w)) z by
        fun_prop).mul (spectral_off_poles hm (zero_le_one.trans ht) z hz.1 hn))
    (shifted_residue hc hm (zero_le_one.trans ht) t) hl h.1 (shifted_edges hc hr ht hu)
  by
    rw [h.2, tsum_div_const, show 2 * (Real.pi : ℂ) = ↑(2 * Real.pi) by simp,
      mul_div_cancel₀ _ tau_ne] at hv
    exact sub_eq_iff_eq_add.mpr ((sub_eq_iff_eq_add.mp hv).trans (add_comm _ _))

private lemma smoothing_expansion [NullSingletonClass μ] (hc : Conditions)
    (hm : ∀ᵐ v ∂μ, v ∈ Icc (0 : ℝ) 1) (hr : Rapid μ) :
    ∃ C : ℝ, ∀ᶠ T in atTop, ∃ c : ZeroZeta → ℂ, Summable c ∧
      ∀ t : ℝ, 0 < t → ‖forwardSmooth μ T t - seriesValue c t‖ ≤
        Real.exp (T * (9 / 64) - t / 8) * C :=
  let ⟨g, hg, h⟩ := left_majorant hc.1 hr
  ⟨∫ y, g y, ((eventually_ge_atTop 1).and (rapidly_summable hc hr)).mono fun T ht ↦
    ⟨_, ht.2, fun t hu ↦
      let F := vertical (shiftIntegrand (spectrum μ T) t) leftLine
      let K := Real.exp (T * (9 / 64) - t / 8)
      have hf : Continuous F :=
        continuous_iff_continuousAt.mpr fun y ↦
          let z : ℂ := leftLine + y * Complex.I
          have hz : z.re = leftLine := by simp [z]
          have hn : ∀ ρ, z ≠ spectralPole ρ := fun ρ he ↦ left_neg.ne
            (hz.symm.trans ((congrArg Complex.re he).trans (pole_re hc.1 ρ)))
          have hv := (show DifferentiableAt ℂ
            (fun w ↦ Complex.exp (↑(2 * Real.pi * t) * w)) z by fun_prop).mul
              (spectral_off_poles hm (zero_le_one.trans ht.1) z hz.ge hn)
          hv.continuousAt.comp (f := fun y : ℝ ↦ (leftLine : ℂ) + y * Complex.I) (by fun_prop)
      have hi : Integrable F := (hg.const_mul K).mono' hf.aestronglyMeasurable
        (Eventually.of_forall (h T ht.1 t))
      (congrArg norm (shifted_pointwise hc hm hr ht.1 hu ht.2 hi)).le.trans
        ((norm_integral_le_of_norm_le (hg.const_mul K) (Eventually.of_forall (h T ht.1 t))).trans_eq (integral_const_mul _ _))⟩⟩

private lemma forward_fine (hm : ∀ᵐ v ∂μ, v ∈ Icc (0 : ℝ) 1) (ht : 0 ≤ T)
    (t : ℝ) :
    ‖forwardSmooth μ T t - signal t‖ ≤
      2 * mainBound * Real.exp 1 * Real.exp (3 * t / 4 - T) + Real.exp (-t / 4) :=
  have hi : Integrable (fun v ↦ signal (t + v * Real.exp (-T))) μ :=
    Integrable.of_bound (signal_measurable.comp (by fun_prop)).aestronglyMeasurable _
      (hm.mono fun _ hv ↦ smooth_point_bound le_rfl hv)
  have hb (v : ℝ) (hv : v ∈ Icc (0 : ℝ) 1) :
      ‖signal (t + v * Real.exp (-T)) - signal t‖ ≤
        2 * mainBound * Real.exp 1 * Real.exp (3 * t / 4 - T) + Real.exp (-t / 4) :=
    have hp := Real.exp_pos (-T)
    have h₁ : v * Real.exp (-T) ≤ Real.exp (-T) := mul_le_of_le_one_left hp.le hv.2
    have h₂ := h₁.trans (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht))
    have hu : t ≤ t + v * Real.exp (-T) := le_add_of_nonneg_right (mul_nonneg hv.1 hp.le)
    have h₃ : Real.exp (t + v * Real.exp (-T)) * (t + v * Real.exp (-T) - t) ≤
        Real.exp (t + 1 - T) :=
      (mul_le_mul_of_nonneg_left ((add_sub_cancel_left _ _).le.trans h₁)
        (Real.exp_pos _).le).trans
          ((Real.exp_add _ _).symm.le.trans (Real.exp_le_exp.mpr (by linarith)))
    (signal_increment hu).trans ((mul_le_mul_of_nonneg_left
      (add_le_add_left (mul_le_mul_of_nonneg_left h₃ (mul_nonneg zero_le_two mainBound_pos.le)) _)
      (Real.exp_pos _).le).trans_eq (by
        rw [mul_add, mul_one, mul_left_comm, ← Real.exp_add, mul_assoc (2 * mainBound),
          ← Real.exp_add, show -t / 4 + (t + 1 - T) = 1 + (3 * t / 4 - T) by ring]))
  by simpa only [integral_sub hi (integrable_const _), integral_const, probReal_univ, one_smul,
      mul_one, forwardSmooth] using norm_integral_le_of_norm_le_const
        (f := fun v ↦ signal (t + v * Real.exp (-T)) - signal t)
        (hm.mono hb)

end Pointwise

section Recurrence

open Set

private abbrev Phases := ZeroZeta → Metric.closedBall (0 : ℂ) 1

private def phase (s : ℝ) : Phases :=
  fun ρ ↦ ⟨wave (frequency ρ) s, by simp [wave, Complex.norm_exp]⟩

private def phaseGap (c : ZeroZeta → ℂ) (x y : Phases) : ℝ :=
  ∑' ρ, ‖c ρ‖ * ‖(x ρ).val - (y ρ).val‖

private lemma gap_continuous {c : ZeroZeta → ℂ} (hc : Summable c) (x : Phases) :
    Continuous (phaseGap c x) :=
  continuous_tsum
    (f := fun ρ (y : Phases) ↦ ‖c ρ‖ * ‖(x ρ).val - (y ρ).val‖)
    (fun _ ↦ by fun_prop) (hc.norm.mul_right 2) fun ρ y ↦
    have hx : ‖(x ρ).val‖ ≤ 1 := by simpa only [Metric.mem_closedBall, dist_zero_right] using (x ρ).property
    have hy : ‖(y ρ).val‖ ≤ 1 := by simpa only [Metric.mem_closedBall, dist_zero_right] using (y ρ).property
    have h := (norm_sub_le (x ρ).val (y ρ).val).trans
      ((add_le_add hx hy).trans_eq one_add_one_eq_two)
    (Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))).le.trans
      (mul_le_mul_of_nonneg_left h (norm_nonneg _))

private lemma phase_cover {c : ZeroZeta → ℂ} (hc : Summable c) {ε : ℝ} (he : 0 < ε) :
    ∃ S : Finset ℝ, ∀ t, ∃ s ∈ S, phaseGap c (phase s) (phase t) < ε :=
  let U (s : ℝ) := {x | phaseGap c (phase s) x < ε}
  have hu : ∀ s, IsOpen (U s) :=
    fun s ↦ isOpen_lt (gap_continuous hc (phase s)) continuous_const
  have hh : closure (range phase) ⊆ ⋃ s, U s :=
    fun x hx ↦
      have hz : phaseGap c x x < ε := by simpa [phaseGap] using he
      let ⟨y, hy, s, hs⟩ := (_root_.mem_closure_iff.mp hx) _
        (isOpen_lt (gap_continuous hc x) (continuous_const (y := ε))) hz
      have ht : phaseGap c x y < ε := hy
      have hu : phaseGap c (phase s) x = phaseGap c x (phase s) :=
        tsum_congr fun _ ↦ congrArg (_ * ·) (norm_sub_rev _ _)
      mem_iUnion.mpr ⟨s, hu.trans_lt (hs.symm ▸ ht)⟩
  let ⟨S, hS⟩ := isClosed_closure.isCompact.elim_finite_subcover U hu hh
  ⟨S, fun t ↦
    let ⟨s, hs, he⟩ := mem_iUnion₂.mp (hS (subset_closure (mem_range_self t)))
    ⟨s, hs, he⟩⟩

private lemma phase_translate {c : ZeroZeta → ℂ} (hc : Summable c) (s t a : ℝ) :
    ‖seriesValue c (s + a) - seriesValue c (t + a)‖ ≤ phaseGap c (phase s) (phase t) :=
  have ha := phase_summable hc (s + a)
  have hb := phase_summable hc (t + a)
  have he (w : ℝ) (u : ℝ) : wave w (u + a) = wave w u * wave w a := by
    simp only [wave, Complex.ofReal_add, mul_add, Complex.exp_add]
  have h₁ (w : ℝ) : ‖wave w a‖ = 1 := by simp [wave, Complex.norm_exp]
  calc
    _ = ‖∑' ρ, (c ρ * wave (frequency ρ) (s+a) - c ρ * wave (frequency ρ) (t+a))‖ :=
      congrArg norm (ha.tsum_sub hb).symm
    _ ≤ _ := (norm_tsum_le_tsum_norm (ha.sub hb).norm).trans_eq <|
      tsum_congr fun ρ ↦ by simp only [he, ← mul_sub, ← sub_mul,
        norm_mul, h₁, mul_one, phase]



private def excess (τ A x : ℝ) : ℝ := max (τ * x - A) 0

private def excessTime (τ A t : ℝ) : ℝ := excess τ A (signal t).re

private lemma excess_cont (τ A : ℝ) : Continuous (excess τ A) :=
  ((continuous_const.mul continuous_id).sub continuous_const).max continuous_const

private lemma excess_nonneg (τ A x : ℝ) : 0 ≤ excess τ A x := le_max_right _ _

private lemma excess_bound (τ A x : ℝ) : excess τ A x ≤ τ ^ 2 + |A| + x ^ 2 :=
  max_le (by nlinarith [neg_le_abs A, sq_nonneg (τ - x), sq_nonneg x, sq_nonneg τ])
    (by positivity)

private lemma excess_integrable (τ A : ℝ) {ν : Measure ℝ} [IsFiniteMeasure ν]
    (hi : Integrable (fun x : ℝ ↦ x ^ 2) ν) : Integrable (excess τ A) ν :=
  ((integrable_const (τ ^ 2 + |A|)).add hi).mono' (excess_cont τ A).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ (Real.norm_of_nonneg (excess_nonneg τ A x)).le.trans
      (excess_bound τ A x))

private lemma clipped_excess (τ A : ℝ) (n : ℕ) :
    ∃ f : BoundedContinuousFunction ℝ ℝ, (∀ x, τ * x ≤ A → f x = 0) ∧
      ∀ x, excess τ A x ≤ f x + (x ^ 2 - clipped n x) :=
  let K := τ ^ 2 + |A| + n
  have hk : 0 ≤ K := by positivity
  have hf : Continuous (fun x ↦ min (excess τ A x) K) :=
    (excess_cont τ A).min continuous_const
  let F := BoundedContinuousFunction.ofNormedAddCommGroup _ hf K
    (fun x ↦ (Real.norm_of_nonneg (le_min (excess_nonneg τ A x) hk)).le.trans (min_le_right _ _))
  have h₁ (x : ℝ) : F x = min (excess τ A x) K := rfl
  ⟨F, fun x hx ↦ (h₁ x).trans (by simp [excess, sub_nonpos.mpr hx, hk]),
    fun x ↦
      have he : clipped n x = min (x ^ 2) (n : ℝ) := rfl
      have hh : excess τ A x ≤ τ ^ 2 + |A| + x ^ 2 := excess_bound τ A x
      by rw [h₁, he, ← min_add_add_right]
         exact le_min (le_add_of_nonneg_right (sub_nonneg.mpr (min_le_left _ _)))
           (by unfold K; linarith [min_le_right (x ^ 2) (n : ℝ)])⟩

private lemma excess_zero (hc : Conditions) (ν : ProbabilityMeasure ℝ)
    (hw : Tendsto empirical atTop (𝓝 ν)) (τ A : ℝ)
    (ha : ∀ x ∈ (ν : Measure ℝ).support, τ * x ≤ A) :
    Tendsto (fun U ↦ (∫ t in Ioc 0 U, excessTime τ A t) / U) atTop (𝓝 0) :=
  let S := ∑' ρ, ‖coefficient ρ‖ ^ 2
  have hlim : Tendsto (fun T ↦ ∫ x, excess τ A x ∂(empirical T)) atTop (𝓝 0) :=
    tendsto_order.mpr ⟨fun _ he ↦ Eventually.of_forall fun _ ↦
      he.trans_le (integral_nonneg (excess_nonneg τ A)), fun ε he ↦
      let ⟨n, hn⟩ := ((clipped_moments hc ν hw).eventually_const_lt (sub_lt_self S he)).exists
      let ⟨f, hf, hb⟩ := clipped_excess τ A n
      have h0 : (∫ x, f x ∂ν) = 0 := (integral_congr_ae
        (show f =ᵐ[(ν : Measure ℝ)] (fun _ ↦ (0 : ℝ)) from
          (show ∀ᵐ x ∂(ν : Measure ℝ), x ∈ (ν : Measure ℝ).support from
            Measure.support_mem_ae).mono fun x h ↦ hf x (ha x h))).trans (integral_zero _ _)
      have ht := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hw
      have hk := (ht f).add ((signal_energy hc).sub (ht (clipped n)))
      have hl : (∫ x, f x ∂ν) + (S - ∫ x, clipped n x ∂ν) < ε :=
        by rw [h0, zero_add]; exact sub_lt_comm.mp hn
      ((hk.eventually_lt_const hl).and (eventually_gt_atTop 0)).mono fun T h ↦
        have hx := (empirical_square h.2).1
        have hy := (clipped n).integrable (empirical T : Measure ℝ)
        (integral_mono (excess_integrable τ A hx) ((f.integrable _).add (hx.sub hy)) hb).trans_lt
          (by simpa only [integral_add' (f.integrable _) (hx.sub hy), integral_sub' hx hy,
            (empirical_square h.2).2] using h.1)⟩
  hlim.congr' ((eventually_gt_atTop 0).mono fun T ht ↦ by
    rw [empirical_integral _ (excess_cont τ A), window_eq ht, integral_smul_measure,
      ENNReal.toReal_inv, ENNReal.toReal_ofReal ht.le, smul_eq_mul]
    exact (div_eq_inv_mul _ _).symm)

private lemma excessTime_bound (τ A b t : ℝ) (ht : t ≤ b) :
    ‖excessTime τ A t‖ ≤ τ ^ 2 + |A| + (mainBound * Real.exp (3 * b / 4)) ^ 2 :=
  (Real.norm_of_nonneg (excess_nonneg τ A _)).le.trans
    ((excess_bound τ A _).trans (add_le_add_right
      ((signal_sq t).symm.le.trans (pow_le_pow_left₀ (norm_nonneg _)
        ((signal_bound _).trans (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (by linarith)) mainBound_pos.le)) 2)) _))

private lemma excessTime_measurable (τ A : ℝ) : Measurable (excessTime τ A) :=
  (excess_cont τ A).measurable.comp measurable_real_signal

private lemma excessTime_local (τ A U : ℝ) : IntegrableOn (excessTime τ A) (Ioc 0 U) :=
  Integrable.of_bound (excessTime_measurable τ A).aestronglyMeasurable _
    (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ excessTime_bound τ A U t ht.2)

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {T : ℝ}

private def averageExcess (μ : Measure ℝ) (T τ A t : ℝ) : ℝ :=
  ∫ v, excessTime τ A (t + v * Real.exp (-T)) ∂μ

private lemma positive_control (hm : ∀ᵐ v ∂μ, v ∈ Icc (0 : ℝ) 1)
    (T τ A t : ℝ) :
    τ * (forwardSmooth μ T t).re - A ≤ averageExcess μ T τ A t :=
  have hi : Integrable (fun v ↦ signal (t + v * Real.exp (-T))) μ :=
    Integrable.of_bound (signal_measurable.comp (by fun_prop)).aestronglyMeasurable _
      (hm.mono fun _ hv ↦ smooth_point_bound le_rfl hv)
  have hj : Integrable (fun v ↦ excessTime τ A (t + v * Real.exp (-T))) μ :=
    Integrable.of_bound ((excessTime_measurable τ A).comp (by fun_prop)).aestronglyMeasurable _
      (hm.mono fun _ hv ↦ excessTime_bound τ A (t + Real.exp (-T)) _
        (add_le_add_right (mul_le_of_le_one_left (Real.exp_pos _).le hv.2) _))
  have hu := integral_mono ((hi.re.const_mul τ).sub (integrable_const A)) hj
    (fun _ ↦ le_max_left _ _)
  by simpa only [integral_sub' (hi.re.const_mul τ) (integrable_const A), integral_const_mul,
      integral_re hi, integral_const, probReal_univ, one_smul, forwardSmooth, averageExcess] using! hu

private lemma shifted_average_bound (hm : ∀ᵐ v ∂μ, v ∈ Icc (0 : ℝ) 1)
    (T τ A s U : ℝ) (hs : 0 ≤ s) (hu : s + Real.exp (-T) ≤ U) :
    IntegrableOn (fun u ↦ averageExcess μ T τ A (u+s)) (Ioc 0 U) ∧
      (∫ u in Ioc 0 U, averageExcess μ T τ A (u+s)) ≤
        ∫ u in Ioc 0 (2*U), excessTime τ A u :=
  let m := volume.restrict (Ioc 0 U)
  let F := fun u v ↦ excessTime τ A (u + s + v * Real.exp (-T))
  have hU : 0 < U := (add_pos_of_nonneg_of_pos hs (Real.exp_pos _)).trans_le hu
  have hd (v : ℝ) (hv : v ∈ Icc (0 : ℝ) 1) :
      s + v * Real.exp (-T) ∈ Icc 0 U :=
    ⟨add_nonneg hs (mul_nonneg hv.1 (Real.exp_pos _).le),
      (add_le_add_right (mul_le_of_le_one_left (Real.exp_pos _).le hv.2) _).trans hu⟩
  have hi : Integrable (Function.uncurry F) (m.prod μ) :=
    have h₁ : ∀ᵐ z ∂m.prod μ, z.1 ∈ Ioc 0 U :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
    have h₂ : ∀ᵐ z ∂m.prod μ, z.2 ∈ Icc 0 1 := Measure.quasiMeasurePreserving_snd.ae hm
    have hf : Measurable (Function.uncurry F) :=
      (excessTime_measurable τ A).comp
        (show Measurable (fun z : ℝ × ℝ ↦ z.1 + s + z.2 * Real.exp (-T)) by fun_prop)
    Integrable.of_bound hf.aestronglyMeasurable _ ((h₁.and h₂).mono fun z hz ↦
      excessTime_bound τ A (2 * U) _ (show z.1 + s + z.2 * Real.exp (-T) ≤ 2 * U from
        by linarith [(hd _ hz.2).2, hz.1.2]))
  have hb : ∀ᵐ v ∂μ, (∫ u, F u v ∂m) ≤ ∫ u in Ioc 0 (2*U), excessTime τ A u :=
    hm.mono fun v hv ↦
      let d := s + v * Real.exp (-T)
      have he : (∫ u, F u v ∂m) = ∫ u in Ioc (0+d) (U+d), excessTime τ A u := by
        simpa only [intervalIntegral.integral_of_le hU.le,
          intervalIntegral.integral_of_le (add_le_add_left hU.le d), F, m, d, add_assoc] using
            intervalIntegral.integral_comp_add_right (a := 0) (b := U) (excessTime τ A) d
      he.le.trans (setIntegral_mono_set (excessTime_local τ A (2 * U))
        (Eventually.of_forall fun _ ↦ excess_nonneg τ A _)
        (Eventually.of_forall fun _ hz ↦ ⟨(show 0 ≤ 0 + d from
          le_add_of_nonneg_right (hd v hv).1).trans_lt hz.1,
          hz.2.trans (show U+d ≤ 2*U by linarith [show d ≤ U from (hd v hv).2])⟩))
  ⟨hi.integral_prod_left, (integral_integral_swap hi).le.trans
    ((integral_mono_ae hi.integral_prod_right (integrable_const _) hb).trans_eq
      (by simp))⟩

private lemma no_positive_cover (hm : ∀ᵐ v ∂μ, v ∈ Icc (0 : ℝ) 1) (T τ A : ℝ)
    (hz : Tendsto (fun U ↦ (∫ t in Ioc 0 U, excessTime τ A t) / U) atTop (𝓝 0))
    (S : Finset ℝ) (d : ℝ → ℝ) (hd : ∀ s ∈ S, 0 ≤ d s)
    (ε : ℝ) (he : ∀ t : ℝ, 0 ≤ t → ∃ s ∈ S, ε ≤ averageExcess μ T τ A (t + d s)) :
    ε ≤ 0 :=
  let G s u := averageExcess μ T τ A (u + d s)
  let I U := ∫ t in Ioc 0 (2 * U), excessTime τ A t
  have hi : Tendsto (fun U ↦ I U / (2*U)) atTop (𝓝 0) :=
    hz.comp (tendsto_id.const_mul_atTop zero_lt_two)
  have hv : Tendsto (fun U ↦ (S.card : ℝ) * 2 * (I U / (2 * U))) atTop (𝓝 0) :=
    by simpa only [mul_zero] using hi.const_mul ((S.card : ℝ) * 2)
  have hj : ∀ᶠ U in atTop, ∀ s ∈ S, d s + Real.exp (-T) ≤ U :=
    (eventually_all_finset S).mpr fun _ _ ↦ eventually_ge_atTop _
  ge_of_tendsto hv (((eventually_gt_atTop 0).and hj).mono fun U hU ↦
    have hb := fun s hs ↦ shifted_average_bound hm T τ A (d s) U (hd s hs) (hU.2 s hs)
    have hg : ∀ s ∈ S, Integrable (G s) (volume.restrict (Ioc 0 U)) :=
      fun s hs ↦ (hb s hs).1
    have hn (t s : ℝ) : 0 ≤ G s t := integral_nonneg fun _ ↦ excess_nonneg τ A _
    have hl : ∀ t ∈ Ioc 0 U, ε ≤ ∑ s ∈ S, G s t :=
      fun t ht ↦
        let ⟨s, hs, h⟩ := he t ht.1.le
        h.trans (Finset.single_le_sum (fun i _ ↦ hn t i) hs)
    have hh : U * ε ≤ (S.card : ℝ) * I U := calc
      _ = ∫ _t in Ioc 0 U, ε := by simp [Real.volume_real_Ioc_of_le hU.1.le]
      _ ≤ ∫ t in Ioc 0 U, ∑ s ∈ S, G s t :=
        setIntegral_mono_on (integrable_const _) (integrable_finsetSum _ hg) measurableSet_Ioc hl
      _ = ∑ s ∈ S, ∫ t in Ioc 0 U, G s t := integral_finsetSum S hg
      _ ≤ ∑ _s ∈ S, I U := Finset.sum_le_sum fun s hs ↦ (hb s hs).2
      _ = _ := by simp
    have hp := hU.1
    by rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
       linarith)

private lemma project_diff {τ : ℝ} (hτ : |τ| = 1) (x y : ℂ) :
    τ * x.re - τ * y.re ≤ ‖x-y‖ :=
  (abs_le.mp (show |τ * x.re - τ * y.re| ≤ ‖x-y‖ from
    by simpa only [← mul_sub, abs_mul, hτ, one_mul, Complex.sub_re] using
      Complex.abs_re_le_norm (x-y))).2

private lemma series_bound (hm : ∀ᵐ v ∂μ, v ∈ Icc (0 : ℝ) 1)
    {τ A : ℝ} (hτ : |τ| = 1)
    (hz : Tendsto (fun U ↦ (∫ t in Ioc 0 U, excessTime τ A t) / U) atTop (𝓝 0))
    {c : ZeroZeta → ℂ} (hs : Summable c)
    (he : Tendsto (fun t ↦ ‖forwardSmooth μ T t - seriesValue c t‖) atTop (𝓝 0))
    (u : ℝ) : τ * (seriesValue c u).re ≤ A :=
  le_of_forall_pos_le_add fun ε hp ↦
    have hε := half_pos hp
    let ⟨S,hS⟩ := phase_cover hs hε
    let ⟨K,hK⟩ := S.finite_toSet.bddAbove
    let ⟨M,hM⟩ := eventually_atTop.1 ((eventually_ge_atTop 0).and
      (he.eventually_le_const hε))
    let d (s : ℝ) := M + K - s
    have hd (s : ℝ) (h : s ∈ S) : 0 ≤ d s := by
      linarith [(hM M le_rfl).1, show s ≤ K from hK h]
    have hbound (t : ℝ) (ht : 0 ≤ t) :
        ∃ s ∈ S, τ * (seriesValue c u).re - A - ε ≤ averageExcess μ T τ A (t + d s) :=
      let r := t + (M + K) - u
      let ⟨s, h, hv⟩ := hS r
      have h₁ : ‖seriesValue c u - seriesValue c (t + d s)‖ ≤ ε / 2 :=
        by simpa only [show s + (u - s) = u by ring,
             show r + (u - s) = t + d s by unfold r d; ring] using
           (phase_translate hs s r (u-s)).trans hv.le
      have h₂ := (hM (t + d s) (by unfold d; linarith [show s ≤ K from hK h])).2
      have h₃ := (project_diff hτ _ _).trans h₁
      have h₄ := (project_diff hτ _ _).trans ((norm_sub_rev _ _).le.trans h₂)
      have h₅ := positive_control hm T τ A (t + d s)
      ⟨s, h, by linarith⟩
    have h := no_positive_cover hm T τ A hz S d hd _ hbound
    by linarith

private lemma exp_rate (a : ℝ) (ha : a < 0) :
    Tendsto (fun t : ℝ ↦ Real.exp (a * t)) atTop (𝓝 0) :=
  Real.tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_neg ha).mpr tendsto_id)

private lemma fixed_error (C T : ℝ) :
    Tendsto (fun t ↦ Real.exp (T * (9 / 64) - t / 8) * C) atTop (𝓝 0) :=
  have h := ((exp_rate (-1 / 8) (by norm_num)).const_mul (Real.exp (T * (9 / 64)))).mul_const C
  by simpa only [mul_zero, zero_mul, ← Real.exp_add, sub_eq_add_neg,
       show ∀ t : ℝ, -1 / 8 * t = -(t / 8) by intro; ring] using h

private lemma diagonal_error (C : ℝ) :
    Tendsto (fun t : ℝ ↦ 2 * mainBound * Real.exp 1 *
      Real.exp (3 * t / 4 - (4 / 5 * t)) + Real.exp (-t / 4) +
        Real.exp (4 / 5 * t * (9 / 64) - t / 8) * C) atTop (𝓝 0) :=
  have h := (((exp_rate (-1 / 20) (by norm_num)).const_mul
    (2 * mainBound * Real.exp 1)).add (exp_rate (-1 / 4) (by norm_num))).add
      ((exp_rate (-1 / 80) (by norm_num)).mul_const C)
  by simpa only [mul_zero, zero_mul, add_zero,
      show ∀ t : ℝ, -1 / 20 * t = 3 * t / 4 - (4 / 5 * t) by intro; ring,
      show ∀ t : ℝ, -1 / 4 * t = -t / 4 by intro; ring,
      show ∀ t : ℝ, -1 / 80 * t = 4 / 5 * t * (9 / 64) - t / 8 by intro; ring] using h

end Recurrence

private lemma support_recovery (hc : Conditions)
    (ν : ProbabilityMeasure ℝ) (hw : Tendsto empirical atTop (𝓝 ν))
    (τ : ℝ) (hτ : |τ| = 1) (A B : ℝ) (hab : A < B)
    (ha : ∀ x ∈ (ν : Measure ℝ).support, τ * x ≤ A) :
    ∀ᶠ t in atTop, τ * (signal t).re ≤ B :=
  let ⟨μ, hp, hn, hm, hr⟩ := kernel_exists
  letI : IsProbabilityMeasure μ := hp
  letI : NullSingletonClass μ := hn
  let ⟨C, he⟩ := smoothing_expansion hc hm hr
  have hz := excess_zero hc ν hw τ A ha
  have hT : Tendsto (fun t : ℝ ↦ 4 / 5 * t) atTop atTop :=
    tendsto_id.const_mul_atTop (by norm_num)
  have hd := (diagonal_error C).eventually_le_const (sub_pos.mpr hab)
  (((eventually_gt_atTop 0).and (hT.eventually he)).and hd).mono fun t ht ↦
    let T := 4 / 5 * t
    let ⟨c, hs, h⟩ := ht.1.2
    have ht' : 0 < t := ht.1.1
    have hh : Tendsto (fun u ↦ ‖forwardSmooth μ T u - seriesValue c u‖) atTop (𝓝 0) :=
      squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
        ((eventually_gt_atTop 0).mono h) (fixed_error C T)
    have h₁ := series_bound hm hτ hz hs hh t
    have h₂ := (project_diff hτ (forwardSmooth μ T t) _).trans (h t ht')
    have h₃ := (project_diff hτ (signal t) (forwardSmooth μ T t)).trans
      ((norm_sub_rev _ _).le.trans (forward_fine hm (show 0 ≤ T by positivity) t))
    have h₄ := ht.2
    by unfold T at h₂ h₃; linarith

/-- Equation (12) for either sign. The equality takes place in the extended reals. -/
theorem squarefree_support (hc : Conditions)
    (ν : ProbabilityMeasure ℝ) (hw : Tendsto empirical atTop (𝓝 ν))
    (τ : ℝ) (hτ : |τ| = 1) :
    (⨆ x ∈ (ν : Measure ℝ).support, (↑(τ * x) : EReal)) =
      limsup (fun t ↦ (↑(τ * (signal t).re) : EReal)) atTop :=
  le_antisymm
    (iSup₂_le fun x hx ↦ le_of_not_gt fun h ↦
      let ⟨A, h₁, h₂⟩ := EReal.exists_between_coe_real h
      h₂.not_ge (EReal.coe_le_coe (support_upper ν hw τ A
        ((eventually_lt_of_limsup_lt h₁).mono fun _ h ↦ (EReal.coe_lt_coe_iff.mp h).le) x hx)))
    (le_of_not_gt fun h ↦
      let ⟨A, h₁, h₂⟩ := EReal.exists_between_coe_real h
      let ⟨B, h₃, h₄⟩ := EReal.exists_between_coe_real h₂
      have ha : ∀ x ∈ (ν : Measure ℝ).support, τ * x ≤ A :=
        fun x hx ↦ EReal.coe_le_coe_iff.mp ((le_iSup₂_of_le x hx le_rfl).trans h₁.le)
      h₄.not_ge (limsup_le_of_le (h := (support_recovery hc ν hw τ hτ A B
        (EReal.coe_lt_coe_iff.mp h₃) ha).mono fun _ ht ↦ EReal.coe_le_coe ht)))


/-- Corollary 2 through (12), including the existence of the very law used in
both support equalities. -/
theorem squarefree_corollary (hc : Conditions) :
    ∃ ν : ProbabilityMeasure ℝ, Tendsto empirical atTop (𝓝 ν) ∧
      Integrable (fun x : ℝ ↦ x ^ 2) (ν : Measure ℝ) ∧
      (∫ x : ℝ, x ^ 2 ∂ν) = (∑' ρ, ‖coefficient ρ‖ ^ 2) ∧
      ∀ τ : ℝ, |τ| = 1 →
        (⨆ x ∈ (ν : Measure ℝ).support, (↑(τ * x) : EReal)) =
          limsup (fun t ↦ (↑(τ * (signal t).re) : EReal)) atTop :=
  let ⟨ν, hw, hi, hm⟩ := squarefree_distribution hc
  ⟨ν, hw, hi, hm, squarefree_support hc ν hw⟩

section CompactSupport

open Asymptotics

private lemma real_norm (t : ℝ) : ‖signal t‖ = |(signal t).re| := by
  simp only [signal, Complex.norm_real, Real.norm_eq_abs, Complex.ofReal_re]

private lemma signal_test (t C : ℝ) :
    ‖signal t‖ ≤ C ↔ ‖error (Real.exp t)‖ ≤ C * ‖(Real.exp t) ^ (1 / 4 : ℝ)‖ :=
  have hp : 0 < (Real.exp t) ^ (1 / 4 : ℝ) := by positivity
  have he : Real.exp (-t / 4) = ((Real.exp t) ^ (1 / 4 : ℝ))⁻¹ := by
    rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, ← Real.exp_neg]
    ring_nf
  by rw [signal, Complex.norm_real, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, he,
    ← div_eq_inv_mul, div_le_iff₀ hp, Real.norm_of_nonneg hp.le]

private lemma pointwise_iff_bounded :
    (error =O[atTop] fun x : ℝ ↦ x ^ (1 / 4 : ℝ)) ↔
      ∃ C : ℝ, ∀ᶠ t in atTop, ‖signal t‖ ≤ C :=
  isBigO_iff.trans ⟨fun ⟨C, hc⟩ ↦
    ⟨C, (Real.tendsto_exp_atTop.eventually hc).mono fun t h ↦ (signal_test t C).mpr h⟩,
    fun ⟨C, hc⟩ ↦
    ⟨C, ((eventually_gt_atTop 0).and (Real.tendsto_log_atTop.eventually hc)).mono
      fun x h ↦ by simpa only [Real.exp_log h.1] using (signal_test _ C).mp h.2⟩⟩

private lemma conditions_of_bounded (C : ℝ) (hc : ∀ᶠ t in atTop, ‖signal t‖ ≤ C) :
    Conditions :=
  let ⟨R, hR⟩ := eventually_atTop.1 hc
  let M := max C (mainBound * Real.exp (3 * R / 4))
  have hb (t : ℝ) : ‖signal t‖ ≤ M :=
    (le_total R t).elim (fun h ↦ (hR t h).trans (le_max_left _ _)) fun h ↦
      (signal_bound _).trans ((mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by linarith)) mainBound_pos.le).trans (le_max_right _ _))
  have ht : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  (conditions_from_means ht (C := M ^ 2)
    ((ht.eventually (eventually_gt_atTop 0)).mono fun n hn ↦
      (window_square signal hn).symm.le.trans
        ((integral_mono (window_l2 signal_localL2 hn).norm.integrable_sq
          (integrable_const _) (fun t ↦ pow_le_pow_left₀ (norm_nonneg _) (hb t) 2)).trans_eq
            (by simp)))).1

/-- A pointwise fourth-root bound for the actual counting error is equivalent
to the three hypotheses together with a compactly supported limiting law. -/
theorem squarefree_compact_iff :
    (error =O[atTop] fun x : ℝ ↦ x ^ (1 / 4 : ℝ)) ↔
      Conditions ∧ ∃ ν : ProbabilityMeasure ℝ, Tendsto empirical atTop (𝓝 ν) ∧
        IsCompact (ν : Measure ℝ).support :=
  pointwise_iff_bounded.trans ⟨fun ⟨C, ht⟩ ↦
    have hc := conditions_of_bounded C ht
    let ⟨ν, hw, _⟩ := squarefree_distribution hc
    have h₁ := support_upper ν hw 1 C <| ht.mono fun t h ↦
      by simpa only [one_mul] using
        (le_abs_self _).trans ((real_norm t).symm.le.trans h)
    have h₂ := support_upper ν hw (-1) C <| ht.mono fun t h ↦
      by simpa only [neg_one_mul] using
        (neg_le_abs _).trans ((real_norm t).symm.le.trans h)
    ⟨hc, ν, hw, (isCompact_Icc (a := -C) (b := C)).of_isClosed_subset
      Measure.isClosed_support fun x hx ↦
        ⟨by linarith [h₂ x hx], by linarith [h₁ x hx]⟩⟩,
    fun ⟨hc, ν, hw, hk⟩ ↦
      let ⟨C, hC⟩ := hk.exists_bound_of_continuousOn
        (show ContinuousOn (fun t : ℝ ↦ t) _ from continuous_id.continuousOn)
      have hb (τ : ℝ) (hτ : |τ| = 1) := support_recovery hc ν hw τ hτ C (C+1)
        (lt_add_one C) fun x hx ↦ (le_abs_self _).trans
          (by simpa only [abs_mul, hτ, one_mul, Real.norm_eq_abs] using hC x hx)
      ⟨C+1, ((hb 1 (by norm_num)).and (hb (-1) (by norm_num))).mono fun t h ↦
        (real_norm t).le.trans (abs_le.mpr ⟨by linarith [h.2], by linarith [h.1]⟩)⟩⟩

end CompactSupport

end Distribution

end SquarefreeMean
