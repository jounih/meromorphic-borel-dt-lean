import ExteriorTransform
open Filter Topology Finset
noncomputable section
namespace MeromorphicBorel

private lemma diagonal {A : Type} [NormedAddCommGroup A] [CompleteSpace A]
    {u : ℕ × ℕ → A} (h : Summable u) :
    ∑' p, u p = ∑' n, ∑ i ∈ range (n+1), u (i, n-i) := by
  simp_rw [← Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => u (i,j))]
  conv_rhs => enter [1, _]; rw [← Finset.sum_finset_coe, ← tsum_fintype (L := .unconditional _)]
  let e := HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)
  rw [← e.tsum_eq u]
  exact (e.summable_iff.mpr h).tsum_sigma' fun _ => (hasSum_fintype _).summable

private lemma diagonal_summable {u : ℕ × ℕ → ℂ}
    (h : Summable fun n => ∑ i ∈ range (n+1), ‖u (i, n-i)‖) : Summable u := by
  apply Summable.of_norm
  let e := HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)
  apply e.summable_iff.mp
  apply (summable_sigma_of_nonneg (fun _ => norm_nonneg _)).mpr
  refine ⟨fun _ => (hasSum_fintype _).summable, ?_⟩
  simp_rw [← Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => ‖u (i,j)‖)] at h
  conv at h => enter [1, _]; rw [← Finset.sum_finset_coe, ← tsum_fintype (L := .unconditional _)]
  exact h

theorem exterior_shift {h : ℂ → ℂ} {C b : ℝ} {a s : ℂ}
    (ha : AnalyticAt ℂ h 0) (hb : 0 ≤ b)
    (bound : ∀ n, ‖iteratedDeriv n h 0‖ ≤ C*b^n) (hs : b + ‖a‖ < ‖s‖) :
    extGerm (fun z => h z * Complex.exp (a*z)) s = extGerm h (s-a) := by
  let c := fun n => iteratedDeriv n h 0
  let u := fun p : ℕ × ℕ => ((p.1+p.2).choose p.1 : ℂ) * c p.1 * a^p.2 / s^(p.1+p.2+1)
  have hp : 0 < ‖s‖ := lt_of_le_of_lt (by positivity) hs
  have hu : Summable u := by
    apply diagonal_summable
    have hq := summable_geometric_of_lt_one (show 0 ≤ (b+‖a‖)/‖s‖ by positivity)
      ((div_lt_one hp).mpr hs)
    refine Summable.of_nonneg_of_le (fun _ => sum_nonneg fun _ _ => norm_nonneg _)
      ?_ (hq.mul_left (C/‖s‖))
    intro n
    rw [div_pow, add_pow, ← mul_div_assoc, Finset.mul_sum, Finset.sum_div]
    apply Finset.sum_le_sum
    intro i hi
    have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
    simp only [u, Nat.add_sub_of_le hi', norm_div, norm_mul, norm_pow, Complex.norm_natCast]
    calc
      _ ≤ (n.choose i : ℝ) * (C*b^i) * ‖a‖^(n-i) / ‖s‖^(n+1) := by gcongr; exact bound i
      _ = _ := by rw [pow_succ]; ring
  have left : extGerm (fun z => h z * Complex.exp (a*z)) s = ∑' p, u p := by
    rw [diagonal hu]
    apply tsum_congr
    intro n
    change iteratedDeriv n (h * fun z => Complex.exp (a*z)) 0 / _ = _
    rw [iteratedDeriv_mul ha.contDiffAt (by fun_prop), Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i hi
    simp only [u, Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hi)), exp_jet, c]
  rw [left, hu.tsum_prod]
  apply tsum_congr
  intro i
  have hn := norm_pos_iff.mp hp
  have hr : ‖a/s‖ < 1 := by rw [norm_div]; exact (div_lt_one hp).mpr (by linarith)
  have ht := (hasSum_choose_mul_geometric_of_norm_lt_one i hr).mul_left (c i / s^(i+1))
  rw [show 1 - a/s = (s-a)/s by rw [sub_div, div_self hn], div_pow (s-a), one_div,
    inv_div, div_mul_eq_mul_div, mul_div_assoc', div_right_comm, mul_div_cancel_right₀ _ (pow_ne_zero _ hn)] at ht
  refine Eq.trans (tsum_congr ?_) ht.tsum_eq
  intro j
  simp only [u, Nat.add_comm i j, div_pow, pow_add]
  ring
end MeromorphicBorel
