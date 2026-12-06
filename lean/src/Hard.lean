import HardTransfer
import HardFiber
import HardTail

namespace Q23

/-- §6: deterministic transfer using low-defect repair, a forward-shifted
window and prefixes of existing long paths; no extendability assumption. -/
theorem hardLimit_of_repair_cooling : Draft.HardTransferStatement := by
  intro ω v F hv hr hc
  have hw := hard_window_large_coefficient ω v hv hr
  have hl := hard_log_limit_of_window ω v F hv hc hw
  exact ⟨hl, hard_root_limit_of_log ω v F hv hl⟩

end Q23

#print axioms Q23.hardLimit_of_repair_cooling
