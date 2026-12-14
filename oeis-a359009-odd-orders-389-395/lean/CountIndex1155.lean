import Std.Tactic

namespace Recovery1155
set_option maxHeartbeats 3500000

def phase (d e k : Nat) : Nat := (2*k+e+2310-d)%2310
def reflection (d e k : Nat) : Nat := (d+2310-(k+e)%1155)%1155
def unphase (d e j : Nat) : Nat := ((j+d+2310-e)/2)%1155
def shift (s k : Nat) : Nat := (k+1155-s)%1155

theorem phase_lt (d e k : Nat) : phase d e k<2310 := Nat.mod_lt _ (by decide)

theorem phase_parity (d e k : Nat) (dH : d≤577) (eH : e≤577) :
    phase d e k%2=(d+e)%2 := by
  unfold phase
  omega

theorem phase_inverts (d e k : Nat) (dH : d≤577) (eH : e≤577) (kH : k<1155) :
    unphase d e (phase d e k)=k := by
  unfold unphase phase
  omega

theorem invert_complement (d e k : Nat) (dH : d≤577) (eH : e≤577) (kH : k<1155) :
    unphase d e (2310-phase d e k)=reflection d e k := by
  unfold unphase phase reflection
  omega

theorem phase_reflect (d e k : Nat) (dH : d≤577) (eH : e≤577) (kH : k<1155) :
    phase d e (reflection d e k)=(2310-phase d e k)%2310 := by
  unfold phase reflection
  omega

theorem canonical_slot (d e k : Nat) (dH : d≤577) (eH : e≤577) (kH : k<1155) :
    ∃ i : Nat,
      i<(1155-(d+e)%2)/2+1 ∧
      (unphase d e ((d+e)%2+2*i)=k ∨
       unphase d e ((d+e)%2+2*i)=reflection d e k) := by
  let p := phase d e k
  have pp : p%2=(d+e)%2 := phase_parity d e k dH eH
  have pl : p<2310 := phase_lt d e k
  by_cases h : p≤1155
  · let i := p/2
    have eq : (d+e)%2+2*i=p := by dsimp [i];omega
    refine ⟨i,by dsimp [i];omega,Or.inl ?_⟩
    rw [eq]
    exact phase_inverts d e k dH eH kH
  · let j := 2310-p
    let i := j/2
    have jh : j≤1155 := by dsimp [j];omega
    have parity : j%2=(d+e)%2 := by dsimp [j];omega
    have eq : (d+e)%2+2*i=j := by dsimp [i];omega
    refine ⟨i,by dsimp [i];omega,Or.inr ?_⟩
    rw [eq]
    exact invert_complement d e k dH eH kH

theorem shift_endpoint (s k e : Nat) (sH : s<1155) (kH : k<1155) (_eH : e≤577) :
    shift s ((k+e)%1155)=(shift s k+e)%1155 := by
  unfold shift
  omega

theorem reflect_endpoint (d e k : Nat) (dH : d≤577) (_eH : e≤577) (kH : k<1155) :
    (reflection d e k+e)%1155=(d+2310-k)%1155 := by
  unfold reflection
  omega

#print axioms canonical_slot
#print axioms shift_endpoint
#print axioms reflect_endpoint
end Recovery1155
