import SoftEstimates
import SoftSubadditive
import SoftMeanLimits

namespace Q23

theorem soft_mean_limits : SoftMeanLimitData :=
  soft_mean_limits_of_estimates_subadditive soft_mean_estimates soft_almost_subadditive

theorem soft_fixed_temperature_limits : SoftFixedTemperatureLimit :=
  soft_fixed_temperature_of_concentration_mean soft_concentration soft_mean_limits

end Q23
#print axioms Q23.soft_mean_limits
#print axioms Q23.soft_fixed_temperature_limits
