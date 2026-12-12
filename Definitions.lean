import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.Eval.Defs
open Filter Topology Metric
noncomputable section
namespace MeromorphicBorel

def taylorCoeff (f : ℂ → ℂ) (n : ℕ) := iteratedDeriv n f 0 / (n.factorial : ℂ)

def borel (f : ℂ → ℂ) (z : ℂ) := ∑' n, taylorCoeff f n / (n.factorial : ℂ) * z ^ n

def NoADE (E : ℂ → ℂ) : Prop :=
  ∀ (r : ℕ) (P : MvPolynomial (Fin (r+1)) (Polynomial ℂ)), P ≠ 0 →
    ∃ z : ℂ, MvPolynomial.eval₂ (Polynomial.evalRingHom z)
      (fun i => iteratedDeriv i.val E z) P ≠ 0

theorem taylorCoeff_geometric (a : ℂ) (n : ℕ) :
    taylorCoeff (fun z => 1 / (1 - a*z)) n = a^n := by
  have aux (k : ℕ) : iteratedDeriv k (fun z : ℂ => 1 / (1 - a*z)) =ᶠ[𝓝 0]
      fun z => (k.factorial : ℂ) * a^k / (1 - a*z)^(k+1) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [iteratedDeriv_succ]
      refine ih.deriv.trans ?_
      have hn : ∀ᶠ z : ℂ in 𝓝 0, 1 - a*z ≠ 0 :=
        (show Continuous (fun z : ℂ => 1 - a*z) by fun_prop).continuousAt.eventually_ne
          (by simp)
      filter_upwards [hn] with z hz
      refine Eq.trans (((hasDerivAt_const z ((k.factorial : ℂ) * a^k)).div
        (((hasDerivAt_id' z).const_mul a |>.const_sub 1).pow (k+1))
          (pow_ne_zero _ hz))).deriv ?_
      simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, Pi.pow_apply, pow_succ]
      field_simp
      ring
  unfold taylorCoeff
  rw [(aux n).eq_of_nhds]
  simp [Nat.factorial_ne_zero]

theorem borel_geometric (a z : ℂ) :
    borel (fun q => 1 / (1 - a*q)) z = Complex.exp (a*z) := by
  rw [borel, Complex.exp_eq_exp_ℂ, ← (NormedSpace.expSeries_div_hasSum_exp (a*z)).tsum_eq]
  apply tsum_congr
  intro n
  rw [taylorCoeff_geometric, mul_pow]
  ring
end MeromorphicBorel
