import Target
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Algebra.Ring.GeomSum

/- Expand the conditional entropy into coordinate integrals. -/

open MeasureTheory
open scoped BigOperators ENNReal

theorem datta_continuous_point (n : ℕ) (i : Fin (n+1)) :
    Continuous (fun u : Fin n → ℝ => dattaSimplexPoint u i) := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [dattaSimplexPoint, Fin.snoc_last]
    change Continuous ((fun _ : Fin n → ℝ => (1 : ℝ)) - fun u => ∑ j, u j)
    exact continuous_const.sub (continuous_finsetSum _ fun j _ => continuous_apply j)
  · simpa [dattaSimplexPoint, Fin.snoc_castSucc] using
      (continuous_apply j : Continuous fun u : Fin n → ℝ => u j)

theorem datta_point_sum {n : ℕ} (u : Fin n → ℝ) : ∑ i, dattaSimplexPoint u i = 1 := by
  rw [Fin.sum_univ_castSucc]
  simp [dattaSimplexPoint]

theorem datta_compact_coords (n : ℕ) : IsCompact (dattaSimplexCoords n) := by
  have hclosed : IsClosed (dattaSimplexCoords n) := by
    have h₁ : IsClosed {u : Fin n → ℝ | ∀ i, 0 ≤ u i} := by
      simpa only [Set.ofPred_forall] using
        isClosed_iInter (fun i : Fin n => isClosed_le continuous_const (continuous_apply i))
    have h₂ : IsClosed {u : Fin n → ℝ | (∑ i, u i) ≤ 1} := by
      exact isClosed_le (continuous_finsetSum _ fun _ _ => continuous_apply _) continuous_const
    exact h₁.inter h₂
  refine (isCompact_Icc (a := (0 : Fin n → ℝ)) (b := 1)).of_isClosed_subset hclosed ?_
  intro u hu
  refine ⟨hu.1, fun i => ?_⟩
  exact (Finset.single_le_sum (fun j _ => hu.1 j) (Finset.mem_univ i)).trans hu.2

theorem datta_integrable_continuous {n : ℕ} {f : (Fin n → ℝ) → ℝ} (h : Continuous f) :
    Integrable f (dattaSimplexLaw n) := by
  unfold dattaSimplexLaw
  exact (h.continuousOn.integrableOn_compact (datta_compact_coords n)).smul_measure
    (ENNReal.natCast_ne_top _)

theorem datta_cyclic_row_entropy {n : ℕ} (t : Fin (n+1) → ℝ) (i : Fin (n+1)) :
    dattaShannonEntropy (dattaCyclicChannel t i) = dattaShannonEntropy t := by
  let e : Equiv.Perm (Fin (n+1)) :=
    ⟨fun j => j-i, fun j => j+i, fun j => sub_add_cancel j i, fun j => add_sub_cancel_right j i⟩
  exact Equiv.sum_comp e (fun j => Real.negMulLog (t j))

theorem datta_weighted_row_entropy {n : ℕ} (p t : Fin (n+1) → ℝ)
    (hweight : (∑ i, p i) = 1) :
    (∑ i, p i * dattaShannonEntropy (dattaCyclicChannel t i)) =
      dattaShannonEntropy t := by
  simp_rw [datta_cyclic_row_entropy]
  rw [← Finset.sum_mul, hweight, one_mul]

theorem datta_integral_reduction {n : ℕ} (p : Fin (n+1) → ℝ)
    (hweight : (∑ i, p i) = 1) :
    dattaChannelMutualInformation p =
      (∑ j, ∫ u, Real.negMulLog (∑ i, p i * dattaSimplexPoint u (j-i)) ∂dattaSimplexLaw n) -
      ∑ j, ∫ u, Real.negMulLog (dattaSimplexPoint u j) ∂dattaSimplexLaw n := by
  unfold dattaChannelMutualInformation
  simp_rw [datta_weighted_row_entropy p _ hweight, dattaShannonEntropy, dattaCyclicChannel]
  have hleft (j : Fin (n+1)) :
      Integrable (fun u => Real.negMulLog (∑ i, p i * dattaSimplexPoint u (j-i))) (dattaSimplexLaw n) :=
    datta_integrable_continuous (Real.continuous_negMulLog.comp
      (continuous_finsetSum _ fun i _ => continuous_const.mul (datta_continuous_point n (j-i))))
  have hright (j : Fin (n+1)) :
      Integrable (fun u => Real.negMulLog (dattaSimplexPoint u j)) (dattaSimplexLaw n) :=
    datta_integrable_continuous (Real.continuous_negMulLog.comp (datta_continuous_point n j))
  rw [integral_sub (integrable_finsetSum _ fun j _ => hleft j)
    (integrable_finsetSum _ fun j _ => hright j)]
  rw [integral_finsetSum _ fun j _ => hleft j, integral_finsetSum _ fun j _ => hright j]

/- Transport permutations of all simplex coordinates to the chart. -/

open MeasureTheory
open scoped BigOperators ENNReal

def dattaChartPerm {n : ℕ} (σ : Equiv.Perm (Fin (n+1))) (u : Fin n → ℝ) :
    Fin n → ℝ :=
  fun i => dattaSimplexPoint u (σ i.castSucc)

theorem datta_point_permute {n : ℕ} (σ : Equiv.Perm (Fin (n+1))) (u : Fin n → ℝ)
    (i : Fin (n+1)) :
    dattaSimplexPoint (dattaChartPerm σ u) i = dattaSimplexPoint u (σ i) := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · have hsum : (∑ j, dattaSimplexPoint u (σ j)) = 1 := by
      rw [Equiv.sum_comp, datta_point_sum]
    rw [Fin.sum_univ_castSucc] at hsum
    simp only [dattaSimplexPoint, Fin.snoc_last, dattaChartPerm] at *
    linarith
  · simp only [dattaSimplexPoint, Fin.snoc_castSucc, dattaChartPerm]

theorem datta_mem_coords_iff {n : ℕ} {u : Fin n → ℝ} :
    u ∈ dattaSimplexCoords n ↔ ∀ j, 0 ≤ dattaSimplexPoint u j := by
  constructor
  · intro h i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa [dattaSimplexPoint, Fin.snoc_last, sub_nonneg] using h.2
    · simpa [dattaSimplexPoint, Fin.snoc_castSucc] using h.1 j
  · intro h
    exact ⟨fun i => by simpa [dattaSimplexPoint, Fin.snoc_castSucc] using h i.castSucc,
      by simpa [dattaSimplexPoint, Fin.snoc_last, sub_nonneg] using h (Fin.last n)⟩

theorem datta_chart_preimage {n : ℕ} (σ : Equiv.Perm (Fin (n+1))) :
    dattaChartPerm σ ⁻¹' dattaSimplexCoords n = dattaSimplexCoords n := by
  ext u
  change dattaChartPerm σ u ∈ dattaSimplexCoords n ↔ u ∈ dattaSimplexCoords n
  simp only [datta_mem_coords_iff, datta_point_permute]
  exact ⟨fun h j => by simpa using h (σ.symm j), fun h j => h (σ j)⟩

theorem datta_chart_comp {n : ℕ} (σ τ : Equiv.Perm (Fin (n+1))) :
    dattaChartPerm σ ∘ dattaChartPerm τ = dattaChartPerm (τ * σ) := by
  funext u i
  exact datta_point_permute τ u (σ i.castSucc)

theorem datta_chart_one {n : ℕ} :
    dattaChartPerm (1 : Equiv.Perm (Fin (n+1))) = id := by
  funext u i
  simp [dattaChartPerm, dattaSimplexPoint]

theorem datta_chart_continuous {n : ℕ} (σ : Equiv.Perm (Fin (n+1))) :
    Continuous (dattaChartPerm σ) :=
  continuous_pi fun i => datta_continuous_point n (σ i.castSucc)

noncomputable def dattaChartEquiv {n : ℕ} (σ : Equiv.Perm (Fin (n+1))) :
    (Fin n → ℝ) ≃ᵐ (Fin n → ℝ) where
  toFun := dattaChartPerm σ
  invFun := dattaChartPerm σ⁻¹
  left_inv u := by
    change (dattaChartPerm σ⁻¹ ∘ dattaChartPerm σ) u = u
    rw [datta_chart_comp, mul_inv_cancel, datta_chart_one]
    rfl
  right_inv u := by
    change (dattaChartPerm σ ∘ dattaChartPerm σ⁻¹) u = u
    rw [datta_chart_comp, inv_mul_cancel, datta_chart_one]
    rfl
  measurable_toFun := (datta_chart_continuous σ).measurable
  measurable_invFun := (datta_chart_continuous σ⁻¹).measurable

/- Use each coordinate transposition to obtain determinant of absolute value one. -/

open MeasureTheory
open scoped BigOperators ENNReal

private def dattaChartLinear {n : ℕ} (σ : Equiv.Perm (Fin (n+1))) :
    (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) where
  toFun u i := Fin.snoc (α := fun _ => ℝ) u (-∑ j,u j) (σ i.castSucc)
  map_add' u v := by
    funext i
    change Fin.snoc (α := fun _ => ℝ) (u+v) (-∑ j,(u+v) j) (σ i.castSucc) =
      Fin.snoc (α := fun _ => ℝ) u (-∑ j,u j) (σ i.castSucc) +
        Fin.snoc (α := fun _ => ℝ) v (-∑ j,v j) (σ i.castSucc)
    refine Fin.lastCases ?_ (fun j => ?_) (σ i.castSucc)
    · simp only [Fin.snoc_last,Pi.add_apply,Finset.sum_add_distrib]
      ring
    · simp
  map_smul' c u := by
    funext i
    change Fin.snoc (α := fun _ => ℝ) (c • u) (-∑ j,(c • u) j) (σ i.castSucc) =
      c * Fin.snoc (α := fun _ => ℝ) u (-∑ j,u j) (σ i.castSucc)
    refine Fin.lastCases ?_ (fun j => ?_) (σ i.castSucc)
    · simp only [Fin.snoc_last,Pi.smul_apply,smul_eq_mul,← Finset.mul_sum]
      ring
    · simp [smul_eq_mul]

private theorem datta_chart_affine {n : ℕ} (σ : Equiv.Perm (Fin (n+1))) (u : Fin n → ℝ) :
    dattaChartPerm σ u = dattaChartLinear σ u + dattaChartPerm σ 0 := by
  funext i
  change dattaSimplexPoint u (σ i.castSucc) =
    Fin.snoc (α := fun _ => ℝ) u (-∑ j,u j) (σ i.castSucc) +
      dattaSimplexPoint 0 (σ i.castSucc)
  refine Fin.lastCases ?_ (fun j => ?_) (σ i.castSucc)
  · simp [dattaSimplexPoint]
    ring
  · simp [dattaSimplexPoint]

private theorem datta_chart_swap_volume {n : ℕ} (a b : Fin (n+1)) :
    MeasurePreserving (dattaChartPerm (Equiv.swap a b)) volume volume := by
  let σ := Equiv.swap a b
  let L := dattaChartLinear σ
  let c := dattaChartPerm σ 0
  have hp (u : Fin n → ℝ) : dattaChartPerm σ u = L u + c := datta_chart_affine σ u
  have hinv (u : Fin n → ℝ) : dattaChartPerm σ (dattaChartPerm σ u) = u := by
    change (dattaChartPerm σ ∘ dattaChartPerm σ) u = u
    rw [datta_chart_comp]
    have hsq : σ * σ = 1 := by
      apply Equiv.ext
      intro i
      exact Equiv.swap_apply_self a b i
    rw [hsq, datta_chart_one]
    rfl
  have hc : L c + c = 0 := by
    have h := hinv 0
    change dattaChartPerm σ c = 0 at h
    rwa [hp] at h
  have hL : L.comp L = LinearMap.id := by
    apply LinearMap.ext
    intro u
    have h := hinv u
    rw [hp (dattaChartPerm σ u), hp u, map_add, add_assoc, hc, add_zero] at h
    exact h
  have hdet : LinearMap.det L * LinearMap.det L = 1 := by
    simpa [LinearMap.det_comp] using congrArg LinearMap.det hL
  have hnonzero : LinearMap.det L ≠ 0 := by
    intro hz
    simp [hz] at hdet
  have habs : |LinearMap.det L| = 1 := by
    have h := congrArg abs hdet
    rw [abs_mul, abs_one] at h
    nlinarith [abs_nonneg (LinearMap.det L)]
  have hvol : MeasurePreserving L volume volume := by
    refine ⟨L.continuous_of_finiteDimensional.measurable, ?_⟩
    rw [Real.map_linearMap_volume_pi_eq_smul_volume_pi hnonzero, abs_inv, habs]
    simp
  have hadd : MeasurePreserving (fun u : Fin n → ℝ => u + c) volume volume := by
    refine ⟨measurable_id.add measurable_const, ?_⟩
    exact map_add_right_eq_self volume c
  change MeasurePreserving (dattaChartPerm σ) volume volume
  convert hadd.comp hvol using 1
  funext u
  exact hp u

theorem datta_chart_volume {n : ℕ} (σ : Equiv.Perm (Fin (n+1))) :
    MeasurePreserving (dattaChartPerm σ) volume volume := by
  induction σ using Equiv.Perm.swap_induction_on with
  | one => rw [datta_chart_one]; exact MeasurePreserving.id volume
  | swap_mul σ i j _ ih =>
    rw [← datta_chart_comp]
    exact ih.comp (datta_chart_swap_volume i j)

theorem datta_chart_law {n : ℕ} (σ : Equiv.Perm (Fin (n+1))) :
    MeasurePreserving (dattaChartPerm σ) (dattaSimplexLaw n) (dattaSimplexLaw n) := by
  let e := dattaChartEquiv σ
  have he : MeasurePreserving e volume volume := datta_chart_volume σ
  refine ⟨e.measurable, ?_⟩
  unfold dattaSimplexLaw
  change Measure.map e ((n.factorial : ℝ≥0∞) • volume.restrict (dattaSimplexCoords n)) =
    (n.factorial : ℝ≥0∞) • volume.restrict (dattaSimplexCoords n)
  rw [Measure.map_smul _ e.measurable.aemeasurable]
  congr 1
  have hpre : e ⁻¹' dattaSimplexCoords n = dattaSimplexCoords n := datta_chart_preimage σ
  calc
    Measure.map e (volume.restrict (dattaSimplexCoords n)) =
        Measure.map e (volume.restrict (e ⁻¹' dattaSimplexCoords n)) := by rw [hpre]
    _ = volume.restrict (dattaSimplexCoords n) := by
      ext t ht
      rw [e.map_apply, Measure.restrict_apply (ht.preimage e.measurable),
        ← Set.preimage_inter, ← e.map_apply, he.map_eq, Measure.restrict_apply ht]

/- Integrate the product-measure slices to obtain the coordinate density. -/

open MeasureTheory Set
open scoped BigOperators ENNReal Pointwise

private def dattaScaledCoords (n : ℕ) (r : ℝ) : Set (Fin n → ℝ) :=
  {u | (∀ i, 0 ≤ u i) ∧ ∑ i, u i ≤ r}

private theorem datta_measurable_scaled (n : ℕ) (r : ℝ) :
    MeasurableSet (dattaScaledCoords n r) := by
  have h₁ : IsClosed {u : Fin n → ℝ | ∀ i, 0 ≤ u i} := by
    simpa only [Set.ofPred_forall] using
      isClosed_iInter (fun i : Fin n => isClosed_le continuous_const (continuous_apply i))
  have h₂ : IsClosed {u : Fin n → ℝ | ∑ i, u i ≤ r} :=
    isClosed_le (continuous_finsetSum _ fun _ _ => continuous_apply _) continuous_const
  exact (h₁.inter h₂).measurableSet

private theorem datta_scaled_eq (n : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    dattaScaledCoords n r = r • dattaSimplexCoords n := by
  ext u
  change ((∀ i, 0 ≤ u i) ∧ ∑ i, u i ≤ r) ↔ u ∈ r • dattaSimplexCoords n
  rcases hr.eq_or_lt with h | h
  · subst r
    constructor
    · intro hu
      refine ⟨0, ⟨fun i => le_rfl, by simp⟩, ?_⟩
      funext i
      have hi := Finset.single_le_sum (fun j _ => hu.1 j) (Finset.mem_univ i)
      simpa using (le_antisymm (hi.trans hu.2) (hu.1 i)).symm
    · rintro ⟨v, _, rfl⟩
      simp
  · constructor
    · intro hu
      refine ⟨r⁻¹ • u, ⟨fun i => mul_nonneg (inv_nonneg.mpr h.le) (hu.1 i), ?_⟩, ?_⟩
      · change ∑ i, r⁻¹ * u i ≤ 1
        rw [← Finset.mul_sum]
        simpa [h.ne'] using mul_le_mul_of_nonneg_left hu.2 (inv_nonneg.mpr h.le)
      · change r • (r⁻¹ • u) = u
        rw [smul_smul, mul_inv_cancel₀ h.ne', one_smul]
    · rintro ⟨v, hv, rfl⟩
      refine ⟨fun i => mul_nonneg h.le (hv.1 i), ?_⟩
      change ∑ i, r * v i ≤ r
      rw [← Finset.mul_sum]
      simpa using mul_le_mul_of_nonneg_left hv.2 h.le

private theorem datta_scaled_volume (n : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (dattaScaledCoords n r) = r ^ n * volume.real (dattaSimplexCoords n) := by
  have hdim : Module.finrank ℝ (Fin n → ℝ) = n := by simp
  rw [measureReal_def, datta_scaled_eq n hr, Measure.addHaar_smul_of_nonneg volume hr,
    hdim, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr _), measureReal_def]

private theorem datta_fiber (n : ℕ) (x : ℝ) (u : Fin n → ℝ) :
    (Fin.cons x u : Fin (n + 1) → ℝ) ∈ dattaSimplexCoords (n + 1) ↔
      x ∈ Icc (0 : ℝ) 1 ∧ u ∈ dattaScaledCoords n (1 - x) := by
  change ((∀ i, 0 ≤ Fin.cons (α := fun _ => ℝ) x u i) ∧
    ∑ i, Fin.cons (α := fun _ => ℝ) x u i ≤ 1) ↔ _
  simp only [Fin.forall_fin_succ, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
    mem_Icc, dattaScaledCoords, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨hx, hu⟩, h⟩
    have hs : 0 ≤ ∑ i, u i := Finset.sum_nonneg (fun i _ => hu i)
    exact ⟨⟨hx, by linarith⟩, hu, by linarith⟩
  · rintro ⟨⟨hx, _⟩, hu, h⟩
    exact ⟨⟨hx, hu⟩, by linarith⟩

theorem datta_marginal_raw (n : ℕ) {f : ℝ → ℝ} (hf : Continuous f) :
    (∫ u in dattaSimplexCoords (n + 1), f (u 0)) =
      volume.real (dattaSimplexCoords n) * ∫ x in (0 : ℝ)..1, f x * (1 - x) ^ n := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
  let g := (dattaSimplexCoords (n + 1)).indicator (fun u => f (u 0))
  have he : MeasurePreserving e.symm := (volume_preserving_piFinSuccAbove _ 0).symm
  have hs := (datta_compact_coords (n + 1)).measurableSet
  have hg : Integrable g := by
    exact (integrable_indicator_iff hs).2
      ((hf.comp (continuous_apply 0)).continuousOn.integrableOn_compact
        (datta_compact_coords (n + 1)))
  have hp := (he.integrable_comp_emb e.symm.measurableEmbedding).2 hg
  have hinner (x : ℝ) :
      (∫ u : Fin n → ℝ, g (e.symm (x, u))) =
        (Icc (0 : ℝ) 1).indicator (fun x => volume.real (dattaSimplexCoords n) *
          (f x * (1 - x) ^ n)) x := by
    have hcons (u : Fin n → ℝ) : e.symm (x, u) = Fin.cons x u := by
      simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]
    by_cases hx : x ∈ Icc (0 : ℝ) 1
    · rw [indicator_of_mem hx]
      have hfun : (fun u : Fin n → ℝ => g (e.symm (x, u))) =
          (dattaScaledCoords n (1 - x)).indicator (fun _ => f x) := by
        funext u
        rw [hcons]
        by_cases hu : u ∈ dattaScaledCoords n (1 - x)
        · dsimp only [g]
          rw [indicator_of_mem hu, indicator_of_mem ((datta_fiber n x u).2 ⟨hx, hu⟩)]
          simp
        · dsimp only [g]
          rw [indicator_of_notMem hu,
            indicator_of_notMem (fun h => hu ((datta_fiber n x u).1 h).2)]
      rw [hfun, integral_indicator (datta_measurable_scaled _ _), setIntegral_const,
        datta_scaled_volume n (sub_nonneg.mpr hx.2), smul_eq_mul]
      ring
    · rw [indicator_of_notMem hx]
      have hfun : (fun u : Fin n → ℝ => g (e.symm (x, u))) = 0 := by
        funext u
        rw [hcons]
        dsimp only [g]
        rw [indicator_of_notMem (fun h => hx ((datta_fiber n x u).1 h).1)]
        rfl
      rw [hfun]
      simp
  rw [← integral_indicator hs]
  change (∫ u, g u) = _
  rw [← he.integral_comp' g]
  change (∫ q, (g ∘ e.symm) q ∂(volume.prod volume)) = _
  rw [integral_prod _ hp]
  simp only [Function.comp_apply]
  simp_rw [hinner]
  rw [integral_indicator measurableSet_Icc, integral_const_mul,
    intervalIntegral.integral_of_le zero_le_one, integral_Icc_eq_integral_Ioo,
    integral_Ioc_eq_integral_Ioo]

theorem datta_simplex_volume (n : ℕ) :
    volume.real (dattaSimplexCoords n) = (n.factorial : ℝ)⁻¹ := by
  induction n with
  | zero =>
    have h : dattaSimplexCoords 0 = univ := by ext u; simp [dattaSimplexCoords]
    rw [h, measureReal_def]
    simp [volume, Measure.pi_empty_univ]
  | succ n ih =>
    have h := datta_marginal_raw n (continuous_const : Continuous (fun _ : ℝ => (1 : ℝ)))
    rw [setIntegral_const, smul_eq_mul, mul_one, ih] at h
    rw [h]
    simp only [one_mul]
    rw [intervalIntegral.integral_comp_sub_left (f := fun x : ℝ => x ^ n) 1]
    simp [integral_pow, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, div_eq_mul_inv,
      mul_comm]

/- Evaluate the logarithmic moment using the finite geometric sum. -/

open MeasureTheory Set
open scoped BigOperators

private noncomputable def dattaLogMoment (k : ℕ) :=
  ∫ x in (0 : ℝ)..1, -Real.log x * (1 - x) ^ k

private theorem datta_log_moment_integrable (k : ℕ) :
    IntervalIntegrable (fun x : ℝ => -Real.log x * (1 - x) ^ k) volume 0 1 := by
  have h : IntervalIntegrable Real.log volume 0 1 := intervalIntegral.intervalIntegrable_log'
  exact h.neg.mul_continuousOn ((continuous_const.sub continuous_id).pow k).continuousOn

private theorem datta_log_moment (k : ℕ) :
    (k + 1 : ℝ) * dattaLogMoment k = ∑ i ∈ Finset.range (k + 1), 1 / (i + 1 : ℝ) := by
  let s : ℝ → ℝ := fun x => ∑ i ∈ Finset.range (k + 1), (1 - x) ^ i
  have hg (x : ℝ) : x * s x = 1 - (1 - x) ^ (k + 1) := by
    have h := geom_sum_mul (1 - x) (k + 1)
    change s x * (1 - x - 1) = (1 - x) ^ (k + 1) - 1 at h
    linarith
  have hs : Continuous s :=
    continuous_finsetSum _ fun i _ => (continuous_const.sub continuous_id).pow i
  let f : ℝ → ℝ := fun x => Real.negMulLog x * s x
  have hf : Continuous f := Real.continuous_negMulLog.mul hs
  have hrepr : f = fun x => (1 - (1 - x) ^ (k + 1)) * (-Real.log x) := by
    funext x
    change Real.negMulLog x * s x = _
    rw [← hg]
    unfold Real.negMulLog
    ring
  have hderiv (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) :
      HasDerivAt f ((k + 1 : ℝ) * (-Real.log x * (1 - x)^k) - s x) x := by
    rw [hrepr]
    have hpoly : HasDerivAt (fun t : ℝ => 1 - (1 - t) ^ (k + 1))
        ((k + 1 : ℝ) * (1 - x) ^ k) x := by
      convert (hasDerivAt_const x (1 : ℝ)).sub
        (((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).pow (k + 1)) using 1
      · rfl
      · simp only [Nat.cast_succ, Nat.add_one_sub_one, zero_sub, Pi.sub_apply, id_eq]
        ring
    have hl := (Real.hasDerivAt_log hx.1.ne').neg
    convert hpoly.mul hl using 1
    change (k + 1 : ℝ) * (-Real.log x * (1 - x) ^ k) - s x =
      (k + 1 : ℝ) * (1 - x) ^ k * (-Real.log x) + (1 - (1 - x) ^ (k + 1)) * (-x⁻¹)
    rw [← hg x]
    field_simp [hx.1.ne']
    ring
  have hL : IntervalIntegrable (fun x : ℝ => (k + 1 : ℝ) *
      (-Real.log x * (1 - x) ^ k)) volume 0 1 :=
    (datta_log_moment_integrable k).const_mul _
  have hInt := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    zero_le_one hf.continuousOn hderiv
    (hL.sub (hs.intervalIntegrable _ _))
  have hS : (∫ x in (0 : ℝ)..1, s x) = ∑ i ∈ Finset.range (k + 1), 1 / (i + 1 : ℝ) := by
    dsimp only [s]
    rw [intervalIntegral.integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro i _
      rw [intervalIntegral.integral_comp_sub_left (f := fun x : ℝ => x ^ i) 1]
      simp [integral_pow]
    · intro i _
      exact ((continuous_const.sub continuous_id).pow i).intervalIntegrable _ _
  have hzero : f 1 - f 0 = 0 := by simp [f]
  rw [hzero, intervalIntegral.integral_sub hL (hs.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, hS] at hInt
  exact sub_eq_zero.mp hInt

private theorem datta_harmonic_range (k : ℕ) :
    (∑ i ∈ Finset.Icc 2 (k + 2), (1 : ℝ) / i) =
      (∑ i ∈ Finset.range (k + 2), 1 / (i + 1 : ℝ)) - 1 := by
  induction k with
  | zero => norm_num [Finset.sum_range_succ, show Finset.Icc 2 2 = {2} by simp]
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 2 ≤ k + 2 + 1),
      Finset.sum_range_succ, ih]
    push_cast
    ring

theorem datta_entropy_integral (k : ℕ) :
    (k + 2 : ℝ) * (k + 1 : ℝ) *
      (∫ x in (0 : ℝ)..1, Real.negMulLog x * (1 - x) ^ k) =
      ∑ i ∈ Finset.Icc 2 (k + 2), (1 : ℝ) / i := by
  have he : (∫ x in (0 : ℝ)..1, Real.negMulLog x * (1 - x) ^ k) =
      dattaLogMoment k - dattaLogMoment (k + 1) := by
    unfold dattaLogMoment
    rw [← intervalIntegral.integral_sub (datta_log_moment_integrable k)
      (datta_log_moment_integrable (k + 1))]
    apply intervalIntegral.integral_congr
    intro x _
    simp only [Real.negMulLog, pow_succ]
    ring
  have hk : (k + 1 : ℝ) ≠ 0 := by positivity
  have hk' : (k + 2 : ℝ) ≠ 0 := by positivity
  have hprev := (eq_div_iff_mul_eq hk).2 ((mul_comm _ _).trans (datta_log_moment k))
  have hnext : dattaLogMoment (k + 1) =
      (∑ i ∈ Finset.range (k + 2), 1 / (i + 1 : ℝ)) / (k + 2 : ℝ) := by
    apply (eq_div_iff_mul_eq hk').2
    rw [mul_comm]
    simpa only [Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two] using
      datta_log_moment (k + 1)
  have hsum : (∑ i ∈ Finset.range (k + 2), 1 / (i + 1 : ℝ)) =
      (∑ i ∈ Finset.range (k + 1), 1 / (i + 1 : ℝ)) + 1 / (k + 2 : ℝ) := by
    rw [Finset.sum_range_succ (n := k + 1)]
    simp only [Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two]
  rw [he, hprev, hnext, datta_harmonic_range, hsum]
  field_simp [hk, hk']
  ring

/- Combine simplex symmetry and the entropy moment in the frozen proposition. -/

open MeasureTheory
open scoped BigOperators ENNReal

private theorem datta_permute_expectation {n : ℕ} (σ : Equiv.Perm (Fin (n+1)))
    (f : (Fin n → ℝ) → ℝ) :
    (∫ u, f (dattaChartPerm σ u) ∂dattaSimplexLaw n) =
      ∫ u, f u ∂dattaSimplexLaw n := by
  have h : MeasurePreserving (dattaChartEquiv σ) (dattaSimplexLaw n) (dattaSimplexLaw n) :=
    datta_chart_law σ
  exact h.integral_comp' f

private theorem datta_output_expectation {n : ℕ} (p : Fin (n+1) → ℝ)
    (j : Fin (n+1)) :
    (∫ u, Real.negMulLog (∑ i, p i * dattaSimplexPoint u (j-i)) ∂dattaSimplexLaw n) =
      ∫ u, Real.negMulLog (∑ i, p i * dattaSimplexPoint u i) ∂dattaSimplexLaw n := by
  let σ : Equiv.Perm (Fin (n+1)) :=
    ⟨fun i => j - i, fun i => j - i, fun i => sub_sub_cancel j i, fun i => sub_sub_cancel j i⟩
  simpa only [datta_point_permute, σ, Equiv.coe_fn_mk] using datta_permute_expectation σ
    (fun u => Real.negMulLog (∑ i, p i * dattaSimplexPoint u i))

private theorem datta_coord_expectation {n : ℕ} (j : Fin (n+1)) :
    (∫ u, Real.negMulLog (dattaSimplexPoint u j) ∂dattaSimplexLaw n) =
      ∫ u, Real.negMulLog (dattaSimplexPoint u 0) ∂dattaSimplexLaw n := by
  simpa only [datta_point_permute, Equiv.swap_apply_left] using
    datta_permute_expectation (Equiv.swap 0 j) (fun u => Real.negMulLog (dattaSimplexPoint u 0))

private theorem datta_expected_entropy (n : ℕ) :
    (∑ j, ∫ u, Real.negMulLog (dattaSimplexPoint u j) ∂dattaSimplexLaw n) =
      ∑ k ∈ Finset.Icc 2 (n + 1), (1 : ℝ) / k := by
  simp_rw [datta_coord_expectation]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  cases n with
  | zero =>
    have hz : (0 : Fin 1) = Fin.last 0 := by decide
    have hcoord (u : Fin 0 → ℝ) : dattaSimplexPoint u 0 = 1 := by
      rw [hz]
      simp only [dattaSimplexPoint, Fin.snoc_last, Finset.univ_eq_empty, Finset.sum_empty, sub_zero]
    simp only [hcoord, Real.negMulLog_one, integral_zero, mul_zero,
      show Finset.Icc 2 (0 + 1) = ∅ by decide, Finset.sum_empty]
  | succ n =>
    have hcoord (u : Fin (n + 1) → ℝ) : dattaSimplexPoint u 0 = u 0 := by
      change dattaSimplexPoint u (0 : Fin (n + 1)).castSucc = u 0
      simp [dattaSimplexPoint]
    simp_rw [hcoord]
    unfold dattaSimplexLaw
    rw [integral_smul_measure, datta_marginal_raw n Real.continuous_negMulLog,
      datta_simplex_volume]
    simp only [ENNReal.toReal_natCast, smul_eq_mul]
    simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
    have hfac : (n.factorial : ℝ) ≠ 0 := by positivity
    rw [show (↑n + 1 + 1 : ℝ) * ((↑n + 1) * ↑n.factorial *
        ((↑n.factorial)⁻¹ *
          (∫ x in (0 : ℝ)..1, Real.negMulLog x * (1 - x) ^ n))) =
        (n + 2 : ℝ) * (n + 1 : ℝ) *
          (∫ x in (0 : ℝ)..1, Real.negMulLog x * (1 - x) ^ n) by
        field_simp <;> ring]
    exact datta_entropy_integral n

theorem wishpool_solution : wishpool_target_prop := by
  intro n p _ hweight
  rw [datta_integral_reduction p hweight, datta_expected_entropy]
  simp_rw [datta_output_expectation p]
  simp [dattaClassicalSubentropy, Nat.cast_add, nsmul_eq_mul]
