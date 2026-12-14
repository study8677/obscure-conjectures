import Std.Tactic

namespace GeneralOddShell
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

def phase (n d e k : Nat) : Nat := (2*k+e+2*n-d)%(2*n)
def refl (n d e k : Nat) : Nat := (d+2*n-(k+e)%n)%n
def unphase (n d e j : Nat) : Nat := ((j+d+2*n-e)/2)%n
def shift (n s k : Nat) : Nat := (k+n-s)%n

private theorem mod_shift_once (x n : Nat) : (x+n)%n=x%n :=
  Nat.add_mod_right x n

private theorem mod_shift_twice (x n : Nat) : (x+2*n)%n=x%n := by
  rw [Nat.two_mul,←Nat.add_assoc,mod_shift_once,mod_shift_once]

private theorem mod_of_lt_triple (a m : Nat) (h : a<3*m) :
    a=a%m ∨ a=a%m+m ∨ a=a%m+2*m := by
  by_cases H : a<m
  · exact Or.inl (Nat.mod_eq_of_lt H).symm
  · rw [Nat.mod_eq_sub_mod (show a≥m by omega)]
    by_cases A : a-m<m
    · exact Or.inr (Or.inl (by rw [Nat.mod_eq_of_lt A];omega))
    · rw [Nat.mod_eq_sub_mod (show a-m≥m by omega),
          Nat.mod_eq_of_lt (show a-m-m<m by omega)]
      exact Or.inr (Or.inr (by omega))

theorem mod_lt_double_cases (a m : Nat) (h : a<2*m) :
    a=a%m ∨ a=a%m+m := by
  rcases mod_of_lt_triple a m (show a<3*m by omega) with H|H|H
  · exact Or.inl H
  · exact Or.inr H
  · omega

theorem phase_lt {n : Nat} (nh : 0<n) (d e k : Nat) : phase n d e k<2*n :=
  Nat.mod_lt _ (by omega)

theorem phase_cases {n d e k : Nat} (eH : e≤n) (kH : k<n) :
    2*k+e+2*n-d=phase n d e k ∨
    2*k+e+2*n-d=phase n d e k+2*n ∨
    2*k+e+2*n-d=phase n d e k+4*n := by
  have v := mod_of_lt_triple (2*k+e+2*n-d) (2*n) (show 2*k+e+2*n-d<3*(2*n) by omega)
  change _ = phase n d e k ∨ _=phase n d e k+2*n ∨ _=phase n d e k+2*(2*n) at v
  omega

theorem phase_parity {n d e k : Nat} (dH : d≤n) (eH : e≤n) (kH : k<n) :
    phase n d e k%2=(d+e)%2 := by
  rcases phase_cases (d:=d) eH kH with H|H|H <;> omega

theorem phase_inverts {n d e k : Nat} (dH : d≤n) (eH : e≤n) (kH : k<n) :
    unphase n d e (phase n d e k)=k := by
  unfold unphase
  let t := (phase n d e k+d+2*n-e)/2
  change t%n=k
  rcases phase_cases (d:=d) eH kH with H|H|H
  · have eT : t=k+2*n := by dsimp [t];omega
    rw [eT,mod_shift_twice,Nat.mod_eq_of_lt kH]
  · have eT : t=k+n := by dsimp [t];omega
    rw [eT,mod_shift_once,Nat.mod_eq_of_lt kH]
  · have eT : t=k := by dsimp [t];omega
    rw [eT,Nat.mod_eq_of_lt kH]

theorem invert_complement {n d e k : Nat} (dH : d≤n) (eH : e≤n) (kH : k<n) :
    unphase n d e (2*n-phase n d e k)=refl n d e k := by
  unfold unphase refl
  let t := (2*n-phase n d e k+d+2*n-e)/2
  let r := (k+e)%n
  let s := d+2*n-r
  change t%n=s%n
  have pp : phase n d e k<2*n := phase_lt (by omega) _ _ _
  have rH : r<n := Nat.mod_lt _ (by omega)
  have hr : k+e=r ∨ k+e=r+n := mod_lt_double_cases _ _ (by omega)
  have ht : t+(k+e)=d+n ∨ t+(k+e)=d+2*n ∨ t+(k+e)=d+3*n := by
    rcases phase_cases (d:=d) eH kH with H|H|H <;> dsimp [t] <;> omega
  have hs : s+r=d+2*n := by dsimp [s];omega
  have comp : t=s ∨ t+n=s ∨ t+2*n=s ∨ t=s+n := by omega
  rcases comp with H|H|H|H
  · rw [H]
  · rw [←H,mod_shift_once]
  · rw [←H,mod_shift_twice]
  · rw [H,mod_shift_once]

theorem canonical_slot {n d e k : Nat} (dH : d≤n) (eH : e≤n) (kH : k<n) :
    ∃ i : Nat, i<(n-(d+e)%2)/2+1 ∧
      (unphase n d e ((d+e)%2+2*i)=k ∨
       unphase n d e ((d+e)%2+2*i)=refl n d e k) := by
  let p := phase n d e k
  have pp : p%2=(d+e)%2 := phase_parity dH eH kH
  have pl : p<2*n := phase_lt (by omega) _ _ _
  by_cases h : p≤n
  · let i := p/2
    have eq : (d+e)%2+2*i=p := by dsimp [i];omega
    refine ⟨i,by dsimp [i];omega,Or.inl ?_⟩
    rw [eq]
    exact phase_inverts dH eH kH
  · let j := 2*n-p
    let i := j/2
    have jh : j≤n := by dsimp [j];omega
    have parity : j%2=(d+e)%2 := by dsimp [j];omega
    have eq : (d+e)%2+2*i=j := by dsimp [i];omega
    refine ⟨i,by dsimp [i];omega,Or.inr ?_⟩
    rw [eq]
    exact invert_complement dH eH kH

theorem phase_unphase {n d e j : Nat}
    (dn : d≤n) (en : e≤n) (jn : j<2*n) (par : j%2=(d+e)%2) :
    phase n d e (unphase n d e j)=j := by
  let t := (j+d+2*n-e)/2
  let k := t%n
  have eq : 2*t=j+d+2*n-e := by dsimp [t];omega
  have tt : t<3*n := by dsimp [t];omega
  have tc : t=k ∨ t=k+n ∨ t=k+2*n := mod_of_lt_triple _ _ tt
  change (2*k+e+2*n-d)%(2*n)=j
  rcases tc with H|H|H
  · have S : 2*k+e+2*n-d=j+2*(2*n) := by omega
    rw [S,mod_shift_twice,Nat.mod_eq_of_lt jn]
  · have S : 2*k+e+2*n-d=j+2*n := by omega
    rw [S,mod_shift_once,Nat.mod_eq_of_lt jn]
  · have S : 2*k+e+2*n-d=j := by omega
    rw [S,Nat.mod_eq_of_lt jn]

theorem slot_phase {n d e i : Nat} (h : 0<n) (dn : d≤n) (en : e≤n)
    (ih : i<(n-(d+e)%2)/2+1) :
    let j := (d+e)%2+2*i
    j≤n ∧ phase n d e (unphase n d e j)=j := by
  dsimp only
  have v : (d+e)%2+2*i≤n := by omega
  exact ⟨v,phase_unphase dn en (by omega) (by omega)⟩

#print axioms phase_unphase
#print axioms canonical_slot
end GeneralOddShell
