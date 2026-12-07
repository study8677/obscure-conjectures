import Std

theorem pairingDemand :
    (2*58 : Nat)=116 ∧ (2*58+28 : Nat)=144 := by decide

theorem capsContradictPairing :
    (86 : Nat)<116 ∧ (98 : Nat)<144 := by decide

#print axioms pairingDemand
#print axioms capsContradictPairing
