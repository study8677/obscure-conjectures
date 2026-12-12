import EvenOrbitBase

namespace PentagonEvenOrbit
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option pp.maxSteps 200

theorem row60_1 : checked 3 1 = true := by decide +kernel
theorem row60_2 : checked 3 2 = true := by decide +kernel
theorem row60_3 : checked 3 3 = true := by decide +kernel
theorem row60_4 : checked 3 4 = true := by decide +kernel
theorem row60_5 : checked 3 5 = true := by decide +kernel
theorem row60_6 : checked 3 6 = true := by decide +kernel
theorem row60_7 : checked 3 7 = true := by decide +kernel

end PentagonEvenOrbit
