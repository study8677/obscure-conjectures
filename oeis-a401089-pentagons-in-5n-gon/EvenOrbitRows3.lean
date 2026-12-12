import EvenOrbitBase

namespace PentagonEvenOrbit
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option pp.maxSteps 200

theorem row60_8 : checked 3 8 = true := by decide +kernel
theorem row60_9 : checked 3 9 = true := by decide +kernel
theorem row60_10 : checked 3 10 = true := by decide +kernel
theorem row60_11 : checked 3 11 = true := by decide +kernel
theorem row60_12 : checked 3 12 = true := by decide +kernel
theorem row60_13 : checked 3 13 = true := by decide +kernel
theorem row60_14 : checked 3 14 = true := by decide +kernel

end PentagonEvenOrbit
