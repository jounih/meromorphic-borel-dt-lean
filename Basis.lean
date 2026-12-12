import ExteriorTransform
import PrincipalParts
import Mathlib.Analysis.Complex.TaylorSeries
open Filter Topology Metric FormalMultilinearSeries
noncomputable section
namespace MeromorphicBorel

def atom (a : ℂ) (j : ℕ) (q : ℂ) := (j.factorial : ℂ) * q^j / (1-a*q)^(j+1)

theorem atom_sum {a q : ℂ} (j : ℕ) (hq : ‖a*q‖ < 1) :
    HasSum (fun n => iteratedDeriv n (fun z : ℂ => z^j * Complex.exp (a*z)) 0 * q^n)
      (atom a j q) := by
  simp_rw [monomial_jet]
  let u := fun n : ℕ => (n.choose j : ℂ) * j.factorial * a^(n-j) * q^n
  have hz : ∑ i ∈ Finset.range j, u i = 0 :=
    Finset.sum_eq_zero fun i hi => by simp [u, Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hi)]
  have heq : HasSum (fun n => u (n+j)) (atom a j q) := by
    convert (hasSum_choose_mul_geometric_of_norm_lt_one j hq).mul_left
      ((j.factorial : ℂ) * q^j) using 1
    · funext n
      simp only [u, Nat.add_sub_cancel, mul_pow, pow_add]
      ring
    · unfold atom
      ring
  simpa only [hz, add_zero] using (hasSum_nat_add_iff j).mp heq

lemma jets_of_sum {f : ℂ → ℂ} {c : ℕ → ℂ}
    (hs : ∀ᶠ q in 𝓝 (0 : ℂ), HasSum (fun n => c n * q^n) (f q)) :
    ∀ n, taylorCoeff f n = c n := by
  let p := ofScalars ℂ c
  obtain ⟨q, hq, hn⟩ := ((hs.filter_mono (nhdsWithin_le_nhds (s := {0}ᶜ))).and
    self_mem_nhdsWithin).exists
  have hp : 0 < p.radius := by
    have hl : (‖q‖₊ : ENNReal) ≤ p.radius := by
      apply p.le_radius_of_summable
      simpa only [p, ofScalars_norm, coe_nnNorm, norm_mul, norm_pow] using hq.summable.norm
    exact lt_of_lt_of_le (by simpa using (show q ≠ 0 from hn)) hl
  have he : p.sum =ᶠ[𝓝 0] f := by
    filter_upwards [hs] with z hz
    change ofScalarsSum c z = _
    rw [ofScalars_sum_eq]
    exact hz.tsum_eq
  have h : HasFPowerSeriesAt f p 0 := (p.hasFPowerSeriesOnBall hp).hasFPowerSeriesAt.congr he
  have e := h.analyticAt.hasFPowerSeriesAt.eq_formalMultilinearSeries h
  intro n
  simpa [taylorCoeff, p] using congrArg (fun P : FormalMultilinearSeries ℂ ℂ ℂ => P.coeff n) e

theorem borel_atom (a z : ℂ) (j : ℕ) :
    borel (atom a j) z = z^j * Complex.exp (a*z) := by
  have h : ∀ᶠ q : ℂ in 𝓝 0, ‖a*q‖ < 1 :=
    (isOpen_lt (by fun_prop) continuous_const).mem_nhds (by simp)
  have he := jets_of_sum (h.mono (fun _ hq => atom_sum j hq))
  have ht := Complex.hasSum_taylorSeries_of_entire (c := 0) (z := z)
    (f := fun x : ℂ => x^j * Complex.exp (a*x)) (by fun_prop)
  refine Eq.trans (tsum_congr ?_) ht.tsum_eq
  intro n
  rw [he]
  simp only [sub_zero, smul_eq_mul]
  ring

theorem borel_hasSum {f : ℂ → ℂ} (ha : AnalyticAt ℂ f 0) (z : ℂ) :
    HasSum (fun n => taylorCoeff f n / n.factorial * z^n) (borel f z) := by
  rw [borel_series_eq]
  have h := (borelSeries f).hasSum (x := z) (by rw [borel_radius ha]; simp)
  simpa only [borelSeries, ofScalars_apply_eq, smul_eq_mul] using h

theorem borel_sum {ι : Type} {s : Finset ι} {f : ι → ℂ → ℂ} (z : ℂ)
    (ha : ∀ i ∈ s, AnalyticAt ℂ (f i) 0) :
    borel (fun q => ∑ i ∈ s, f i q) z = ∑ i ∈ s, borel (f i) z := by
  have h := hasSum_sum fun i hi => borel_hasSum (ha i hi) z
  refine Eq.trans (tsum_congr ?_) h.tsum_eq
  intro n
  simp only [taylorCoeff, iteratedDeriv_fun_sum (fun i hi => (ha i hi).contDiffAt),
    Finset.sum_div, Finset.sum_mul]

theorem borel_scale {f : ℂ → ℂ} (z c : ℂ) (ha : AnalyticAt ℂ f 0) :
    borel (fun q => c * f q) z = c * borel f z := by
  refine Eq.trans (tsum_congr ?_) ((borel_hasSum ha z).mul_left c).tsum_eq
  intro n
  simp only [taylorCoeff, iteratedDeriv_const_mul c ha.contDiffAt]
  ring

def weight (a : ℂ) (d i : ℕ) := (d.choose i : ℂ) * a^i / i.factorial

theorem borel_power (a z : ℂ) (d : ℕ) :
    borel (fun q => 1 / (1-a*q)^(d+1)) z =
      (∑ i ∈ Finset.range (d+1), weight a d i * z^i) * Complex.exp (a*z) := by
  have he : (fun q => 1 / (1-a*q)^(d+1)) =ᶠ[𝓝 (0 : ℂ)]
      fun q => ∑ i ∈ Finset.range (d+1), weight a d i * atom a i q := by
    filter_upwards [(show Continuous (fun q : ℂ => 1-a*q) by fun_prop).continuousAt.eventually_ne
      (by simp : 1-a*(0 : ℂ) ≠ 0)] with q hq
    have e : 1 / (1-a*q)^(d+1) = (a*q/(1-a*q) + 1)^d / (1-a*q) := by
      rw [show a*q/(1-a*q) + 1 = 1/(1-a*q) by field_simp; ring, div_pow, one_pow,
        div_div, pow_succ]
    rw [e, add_pow, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    unfold weight atom
    rw [one_pow, div_pow, mul_pow, pow_succ]
    have hn : (i.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
    field_simp
  have ha (i : ℕ) : AnalyticAt ℂ (atom a i) 0 := by
    unfold atom
    fun_prop (disch := simp)
  have h := borel_sum (s := Finset.range (d+1))
    (f := fun i q => weight a d i * atom a i q) z
    (fun i _ => analyticAt_const.mul (ha i))
  simp_rw [borel_scale _ _ (ha _), borel_atom, ← mul_assoc, ← Finset.sum_mul] at h
  refine Eq.trans ?_ h
  apply tsum_congr
  intro n
  rw [taylorCoeff, taylorCoeff, he.iteratedDeriv_eq]

theorem weight_top {a : ℂ} (ha : a ≠ 0) (d : ℕ) : weight a d d ≠ 0 := by
  simp [weight, ha, Nat.factorial_ne_zero]
end MeromorphicBorel
