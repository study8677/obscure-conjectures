import GenericShellCenter
import GenericPuncturedGrid

namespace GeneralOddShell
open Lean.Grind Lean.Grind.OrderedRing IntCap AwgnCompletion A359Topology A359AllOrder
local notation "R" => RatCompletion
set_option maxRecDepth 1000000
set_option maxHeartbeats 9000000

theorem raw_relative_phase {n d e k : Nat}
    (dn : d≤n) (en : e≤n) (kn : k<n) :
    (2*k+e)%(2*n)=(d+phase n d e k)%(2*n) := by
  rcases phase_cases (d:=d) en kn with H|H|H
  · have E : d+phase n d e k=(2*k+e)+2*n := by omega
    rw [E,Nat.add_mod_right]
  · have E : 2*k+e=d+phase n d e k := by omega
    rw [E]
  · have E : 2*k+e=(d+phase n d e k)+2*n := by omega
    rw [E,Nat.add_mod_right]

theorem center_distance_relative_phase {n : Nat} (P : Polygon n) (odd : n%2=1)
    {s t d e : Nat} (sn : s<n) (tn : t<n) (dn : d≤n) (en : e≤n) :
    let j := phase n d e (shift n s t)
    let A := (P.gen.cpow s).add (P.gen.cpow ((s+d)%n))
    let B := (P.gen.cpow t).add (P.gen.cpow ((t+e)%n))
    let p := 2*(halfVal P d).x
    let q := 2*(halfVal P e).x
    (B.sub A).normSq=p*p+q*q-2*p*q*(halfVal P j).x := by
  let k := shift n s t
  let j := phase n d e k
  let A := (P.gen.cpow s).add (P.gen.cpow ((s+d)%n))
  let B := (P.gen.cpow t).add (P.gen.cpow ((t+e)%n))
  let h := halfVal P (2*s+d)
  let v := halfVal P j
  let p := 2*(halfVal P d).x
  let q := 2*(halfVal P e).x
  have kn : k<n := Nat.mod_lt _ (by omega)
  have K : t+n-s=k ∨ t+n-s=k+n := mod_lt_double_cases _ _ (by omega)
  have arg := halfVal_congr P odd _ _ (raw_relative_phase dn en kn)
  have raw : halfVal P (2*t+e)=halfVal P (2*s+(2*k+e)) := by
    apply halfVal_congr P odd
    have m : 2*s+(2*k+e)=2*t+e ∨ 2*s+(2*k+e)=(2*t+e)+2*n := by omega
    rcases m with h1|h2
    · rw [h1]
    · rw [h2,Nat.add_mod_right]
  have bphase : halfVal P (2*t+e)=turn h v := by
    calc
      halfVal P (2*t+e)=halfVal P (2*s+(2*k+e)) := raw
      _=halfVal P (2*s+(d+j)) := by
        rw [halfVal_add P (2*s) (2*k+e),halfVal_add P (2*s) (d+j),arg]
      _=turn h v := by rw [←Nat.add_assoc,halfVal_add]
  have a0 : A=turn h ⟨p,0⟩ := sum_phase_shift_generic P odd s d
  have b0 := sum_phase_shift_generic P odd t e
  rw [bphase,←turn_assoc] at b0
  change B=turn h (turn v ⟨q,0⟩) at b0
  let W := (turn v ⟨q,0⟩).sub ⟨p,0⟩
  have eq : B.sub A=turn h W := by
    rw [a0,b0]
    apply point_ext_rc <;> simp only [W,turn,Point.cmul,Point.sub] <;> grind only
  change (B.sub A).normSq=_
  rw [eq,norm_turn_unit _ _ (halfVal_unit P (2*s+d))]
  have vt := halfVal_unit P j
  change v.normSq=1 at vt
  change W.normSq=p*p+q*q-2*p*q*v.x
  simp only [W,turn,Point.cmul,Point.sub,Point.normSq] at vt ⊢
  grind only

theorem center_distance_relative_slot {n : Nat} (P : Polygon n) (odd : n%2=1)
    {s t d e : Nat} (sn : s<n) (tn : t<n) (dn : d≤n) (en : e≤n) :
    let A := (P.gen.cpow s).add (P.gen.cpow ((s+d)%n))
    let B := (P.gen.cpow t).add (P.gen.cpow ((t+e)%n))
    let p := 2*(halfVal P d).x
    let q := 2*(halfVal P e).x
    ∃ i,i<(n-(d+e)%2)/2+1 ∧
      (B.sub A).normSq=p*p+q*q-2*p*q*(halfVal P ((d+e)%2+2*i)).x := by
  let j := phase n d e (shift n s t)
  let j' := min j (2*n-j)
  have jb : j<2*n := phase_lt (by omega) _ _ _
  have jp : j%2=(d+e)%2 := phase_parity dn en (Nat.mod_lt _ (by omega))
  have L : j'≤n := by dsimp [j'];omega
  have Q : j'%2=(d+e)%2 := by
    by_cases h : j≤2*n-j
    · simpa only [j',Nat.min_eq_left h] using jp
    · rw [show j'=min j (2*n-j) by rfl,Nat.min_eq_right (by omega : 2*n-j≤j)]
      omega
  have M : (halfVal P j').x=(halfVal P j).x := by
    by_cases h : j≤2*n-j
    · rw [show j'=min j (2*n-j) by rfl,Nat.min_eq_left h]
    · rw [show j'=min j (2*n-j) by rfl,Nat.min_eq_right (by omega : 2*n-j≤j),halfVal_complement P odd j (by omega)]
      rfl
  let i := j'/2
  have eq : (d+e)%2+2*i=j' := by dsimp [i];omega
  refine ⟨i,by dsimp [i];omega,?_⟩
  rw [eq,M]
  exact center_distance_relative_phase P odd sn tn dn en

#print axioms center_distance_relative_slot
end GeneralOddShell
