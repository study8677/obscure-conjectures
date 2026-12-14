import Order237FastBox
namespace GeneralOddShell.Order237
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row115 : Array Cut := #[(0,1,119,119),(0,0,119,119),(0,0,119,119),(0,0,119,119)]
theorem pass115 : (List.range' 115 4).all (fun e=>genericRootCutOK 237 S boxAt 115 e row115[e-115]!) = true := by rw [←splitBoxSound]; decide +kernel
def row116 : Array Cut := #[(0,1,119,119),(0,0,119,119),(0,0,119,119)]
theorem pass116 : (List.range' 116 3).all (fun e=>genericRootCutOK 237 S boxAt 116 e row116[e-116]!) = true := by rw [←splitBoxSound]; decide +kernel
def row117 : Array Cut := #[(0,1,119,119),(0,0,119,119)]
theorem pass117 : (List.range' 117 2).all (fun e=>genericRootCutOK 237 S boxAt 117 e row117[e-117]!) = true := by rw [←splitBoxSound]; decide +kernel
def row118 : Array Cut := #[(0,1,119,119)]
theorem pass118 : (List.range' 118 1).all (fun e=>genericRootCutOK 237 S boxAt 118 e row118[e-118]!) = true := by rw [←splitBoxSound]; decide +kernel
end GeneralOddShell.Order237
