import EvenOrbitBase

namespace PentagonEvenOrbit
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option pp.maxSteps 200

theorem row20_1 : checked 1 1 = true := by decide +kernel
theorem row20_2 : checked 1 2 = true := by decide +kernel
theorem row20_3 : checked 1 3 = true := by decide +kernel
theorem row20_4 : checked 1 4 = true := by decide +kernel
theorem row20_5 : checked 1 5 = true := by decide +kernel
theorem row20_6 : checked 1 6 = true := by decide +kernel
theorem row20_7 : checked 1 7 = true := by decide +kernel
theorem row20_8 : checked 1 8 = true := by decide +kernel
theorem row20_9 : checked 1 9 = true := by decide +kernel

end PentagonEvenOrbit
