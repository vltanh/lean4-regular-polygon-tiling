module

public import RegularPolygonTiling.CapFreeSearch

@[expose] public section
namespace RegularPolygonTiling.CapFree

/-! Interval cases are kept separate so the kernel checks each concrete
order independently. The stand-alone integer replay in scripts/ verifies
the same candidate and survivor sets without evaluating Lean. -/

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

/-- The arithmetic test succeeds throughout the finite gap in the original
2012 classification. It includes the exceptional angle keys at order 60. -/
theorem order_test_to_420 (n : ℕ) (hn : AllowedOrder n) (upper : n ≤ 420) :
    orderTest n=true := by
  by_cases finite : n∈finiteOrders
  · exact order_test_at_finite finite
  have lo : 25 ≤ n := by
    obtain ⟨_,_,_,_⟩ := hn
    simp only [finiteOrders,List.mem_cons,List.not_mem_nil,or_false] at finite
    omega
  interval_cases n <;> apply orderTest_of_parts
  all_goals
    intro i hi
    norm_num [Nat.max_def] at hi
    interval_cases i <;> decide +kernel

end RegularPolygonTiling.CapFree
