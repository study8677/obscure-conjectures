import EvenOrbitBase

namespace PentagonEvenOrbit
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option pp.maxSteps 200

theorem row60_15 : checked 3 15 = true := by decide +kernel
theorem row60_16 : checked 3 16 = true := by decide +kernel
theorem row60_17 : checked 3 17 = true := by decide +kernel
theorem row60_18 : checked 3 18 = true := by decide +kernel
theorem row60_19 : checked 3 19 = true := by decide +kernel
theorem row60_20 : checked 3 20 = true := by decide +kernel
theorem row60_21 : checked 3 21 = true := by decide +kernel

end PentagonEvenOrbit
