import Assembly
import CatalogueOrders

namespace Cubic

/-- Every even order starting at 124 supports a cubic hypohamiltonian
graph of girth exactly eight. -/
theorem everyEvenEight (n : ℕ) (he : Even n) (h : 124 ≤ n) : ExistsGraph n 8 :=
  CGCat.instantiate (fun P good sharp => assemble P good sharp) n he h

#print axioms everyEvenEight
end Cubic
