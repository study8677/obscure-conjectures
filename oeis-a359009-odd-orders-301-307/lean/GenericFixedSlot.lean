import GenericOriginalCenter
import GeneralLabelNormalize

namespace GeneralOddShell
open Lean.Grind Lean.Grind.OrderedRing IntCap AwgnCompletion A359Topology A359AllOrder
local notation "R" => RatCompletion
set_option maxRecDepth 1000000
set_option maxHeartbeats 8000000

def foldedPhase (n d e k : Nat) : Nat :=
  min (phase n d e k) (2*n-phase n d e k)

def fixedSlot (n d e k : Nat) : Nat := foldedPhase n d e k / 2

theorem fixedSlot_spec {n d e k : Nat} (dn : d≤n) (en : e≤n) (kn : k<n) :
    let i := fixedSlot n d e k
    i<(n-(d+e)%2)/2+1 ∧ (d+e)%2+2*i=foldedPhase n d e k ∧
      (unphase n d e ((d+e)%2+2*i)=k ∨ unphase n d e ((d+e)%2+2*i)=refl n d e k) := by
  let j := phase n d e k
  let z := foldedPhase n d e k
  let i := fixedSlot n d e k
  have jp : j%2=(d+e)%2 := phase_parity dn en kn
  have jb : j<2*n := phase_lt (by omega) _ _ _
  have fold : z=min j (2*n-j) := rfl
  have ix : i=z/2 := rfl
  have bound : z≤n := by rw [fold];omega
  have parity : z%2=(d+e)%2 := by
    rw [fold]
    by_cases h : j≤2*n-j
    · rwa [Nat.min_eq_left h]
    · rw [Nat.min_eq_right (by omega : 2*n-j≤j)]
      omega
  have iz : (d+e)%2+2*i=z := by omega
  refine ⟨by omega,iz,?_⟩
  rw [iz,fold]
  by_cases h : j≤2*n-j
  · rw [Nat.min_eq_left h]
    exact Or.inl (phase_inverts dn en kn)
  · rw [Nat.min_eq_right (by omega : 2*n-j≤j)]
    exact Or.inr (invert_complement dn en kn)

theorem fixedSlot_center {n : Nat} (P : Polygon n) (odd : n%2=1)
    {s t d e : Nat} (sn : s<n) (tn : t<n) (dn : d≤n) (en : e≤n) :
    let A := (P.gen.cpow s).add (P.gen.cpow ((s+d)%n))
    let B := (P.gen.cpow t).add (P.gen.cpow ((t+e)%n))
    let p := 2*(halfVal P d).x
    let q := 2*(halfVal P e).x
    let k := shift n s t
    let i := fixedSlot n d e k
    (B.sub A).normSq=p*p+q*q-2*p*q*(halfVal P ((d+e)%2+2*i)).x := by
  let k := shift n s t
  let j := phase n d e k
  have kn : k<n := Nat.mod_lt _ (by omega)
  have jb : j<2*n := phase_lt (by omega) _ _ _
  have ix := (fixedSlot_spec dn en kn).2.1
  have folded : (halfVal P (foldedPhase n d e k)).x=(halfVal P j).x := by
    change (halfVal P (min j (2*n-j))).x=(halfVal P j).x
    by_cases h : j≤2*n-j
    · rw [Nat.min_eq_left h]
    · rw [Nat.min_eq_right (by omega : 2*n-j≤j),halfVal_complement P odd j (by omega)]
      rfl
  dsimp only
  rw [show (d+e)%2+2*fixedSlot n d e (shift n s t)=foldedPhase n d e k from ix,folded]
  exact center_distance_relative_phase P odd sn tn dn en

theorem fixedSlot_normalizes_labels {n : Nat} {A B : Nat×Nat}
    (a : ShortLabel n A) (b : ShortLabel n B) :
    let k := shift n a.start b.start
    let i := fixedSlot n a.len b.len k
    ∃ (t : Nat) (f : Bool),
      labelMap n t f A=(0,a.len) ∧ labelMap n t f B=normalizedOther n a.len b.len i := by
  let k := shift n a.start b.start
  have nP := a.sb
  have al := a.lb
  have bl := b.lb
  have aN : a.len<n := by omega
  have bN : b.len<n := by omega
  have kN : k<n := Nat.mod_lt _ (by omega)
  let i := fixedSlot n a.len b.len k
  have h := (fixedSlot_spec (d:=a.len) (e:=b.len) (k:=k) (by omega) (by omega) kN).2.2
  rcases h with h|h
  · let t := n-a.start
    obtain ⟨a0,a1,b0,b1⟩ := normalized_rotation a.sb aN b.sb bN a.step b.step
    change symIx n t false a.start=0 at a0
    change symIx n t false a.stop=a.len at a1
    change symIx n t false b.start=k at b0
    change symIx n t false b.stop=(k+b.len)%n at b1
    refine ⟨t,false,?_,?_⟩
    · rw [labelMap_short t false a,a0,a1]
      simp [sortedPair]
    · rw [labelMap_short t false b,b0,b1]
      change sortedPair k ((k+b.len)%n)=normalizedOther n a.len b.len i
      have H : unphase n a.len b.len ((a.len+b.len)%2+2*i)=k := h
      simp only [normalizedOther,H]
  · let t := a.start+a.len
    let r := refl n a.len b.len k
    obtain ⟨a1,a0,b0,b1⟩ := normalized_reflection a.sb aN b.sb bN a.step b.step
    change symIx n t true a.start=a.len at a1
    change symIx n t true a.stop=0 at a0
    change symIx n t true b.stop=r at b0
    change symIx n t true b.start=(r+b.len)%n at b1
    refine ⟨t,true,?_,?_⟩
    · rw [labelMap_short t true a,a0,a1]
      simp [sortedPair]
    · rw [labelMap_short t true b,b0,b1,sortedPair_comm]
      change sortedPair r ((r+b.len)%n)=normalizedOther n a.len b.len i
      have H : unphase n a.len b.len ((a.len+b.len)%2+2*i)=r := h
      simp only [normalizedOther,H]

#print axioms fixedSlot_normalizes_labels
#print axioms fixedSlot_spec
#print axioms fixedSlot_center
end GeneralOddShell
