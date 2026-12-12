import Extraction
import Jets
import Density
import Isolation
import MeromorphicBorelMain
open MeromorphicBorel
#print axioms MeromorphicBorel.taylorCoeff_geometric
#print axioms MeromorphicBorel.borel_geometric
#print axioms MeromorphicBorel.nonanalytic_counterexample
#print axioms MeromorphicBorel.enumerate_poles
#print axioms MeromorphicBorel.sums_countable
#print axioms MeromorphicBorel.sums_compact
#print axioms MeromorphicBorel.ray_separation
#print axioms MeromorphicBorel.continue_ray
#print axioms MeromorphicBorel.exterior_monomial
#print axioms MeromorphicBorel.exterior_analytic
#print axioms MeromorphicBorel.exterior_shift
#print axioms MeromorphicBorel.borel_jet
#print axioms MeromorphicBorel.disk_subtraction
#print axioms MeromorphicBorel.polePoly_top
#print axioms MeromorphicBorel.borel_decomposition
#print axioms MeromorphicBorel.isolate_sum
#print axioms MeromorphicBorel.exterior_summable
#print axioms MeromorphicBorel.exterior_add

example (a z : ℂ) :
    borel (fun q => 1 / (1 - a*q)) z = Complex.exp (a*z) := borel_geometric a z
#print axioms MeromorphicBorel.good_form_zero
#print axioms MeromorphicBorel.product_bound
#print axioms MeromorphicBorel.jet_bound
#print axioms MeromorphicBorel.jet_exp_poly
#print axioms MeromorphicBorel.jetPoly_top
#print axioms MeromorphicBorel.extract_leading

example {f : ℂ → ℂ} (hm : MeromorphicOn f Set.univ)
    (h₀ : AnalyticAt ℂ f 0) (hi : (poles f).Infinite) : NoADE (borel f) :=
  meromorphic_inf_poles_borel_noADE hm h₀ hi

#print axioms MeromorphicBorel.meromorphic_inf_poles_borel_noADE
