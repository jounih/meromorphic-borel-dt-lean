import Definitions
import Mathlib.Analysis.Calculus.Deriv.Polynomial
open Polynomial
noncomputable section
namespace MeromorphicBorel

theorem product_bound {f g : ℂ → ℂ} {A B a b : ℝ}
    (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0)
    (uf : ∀ n, ‖iteratedDeriv n f 0‖ ≤ A*a^n)
    (ug : ∀ n, ‖iteratedDeriv n g 0‖ ≤ B*b^n) (n : ℕ) :
    ‖iteratedDeriv n (f*g) 0‖ ≤ (A*B)*(a+b)^n := by
  rw [iteratedDeriv_mul hf.contDiffAt hg.contDiffAt, add_pow, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro i _
  rw [norm_mul, norm_mul, Complex.norm_natCast]
  calc
    _ ≤ (n.choose i : ℝ) * (A*a^i) * (B*b^(n-i)) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left (uf i) (by positivity)) (ug _)
        (norm_nonneg _) (mul_nonneg (by positivity) ((norm_nonneg _).trans (uf i)))
    _ = _ := by ring

theorem jet_bound {f : ℂ → ℂ} {A a : ℝ}
    (uf : ∀ n, ‖iteratedDeriv n f 0‖ ≤ A*a^n) (j n : ℕ) :
    ‖iteratedDeriv n (iteratedDeriv j f) 0‖ ≤ (A*a^j)*a^n := by
  have e : iteratedDeriv n (iteratedDeriv j f) = iteratedDeriv (j+n) f := by
    induction n with
    | zero => simp
    | succ n ih => rw [iteratedDeriv_succ, ih, ← Nat.add_assoc, iteratedDeriv_succ]
  rw [e, mul_assoc, ← pow_add]
  exact uf _

def jetPoly (a : ℂ) (Q : Polynomial ℂ) : ℕ → Polynomial ℂ
  | 0 => Q
  | j+1 => derivative (jetPoly a Q j) + C a * jetPoly a Q j

theorem jet_exp_poly (a : ℂ) (Q : Polynomial ℂ) (j : ℕ) :
    iteratedDeriv j (fun z => Q.eval z * Complex.exp (a*z)) =
      fun z => (jetPoly a Q j).eval z * Complex.exp (a*z) := by
  induction j with
  | zero => simp [jetPoly]
  | succ j ih =>
    rw [iteratedDeriv_succ, ih]
    funext z
    refine Eq.trans (((jetPoly a Q j).hasDerivAt z).mul
      ((hasDerivAt_id' z).const_mul a).cexp).deriv ?_
    rw [jetPoly, eval_add, eval_mul, eval_C]
    ring

theorem jetPoly_top (a : ℂ) (Q : Polynomial ℂ) (j : ℕ) :
    (jetPoly a Q j).natDegree ≤ Q.natDegree ∧
    (jetPoly a Q j).coeff Q.natDegree = a^j * Q.leadingCoeff := by
  induction j with
  | zero => simp [jetPoly]
  | succ j ih =>
    rw [jetPoly]
    refine ⟨natDegree_add_le_of_degree_le ?_ ?_, ?_⟩
    · exact (natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans ih.1)
    · exact (natDegree_C_mul_le _ _).trans ih.1
    · rw [coeff_add, coeff_derivative, coeff_eq_zero_of_natDegree_lt
        (ih.1.trans_lt (Nat.lt_succ_self _)), coeff_C_mul, ih.2, pow_succ]
      ring
end MeromorphicBorel
