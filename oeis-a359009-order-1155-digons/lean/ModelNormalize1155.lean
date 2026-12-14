import CountIndex1155
import N1155RotateArrangement

namespace N1155
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 5000000

structure ShortLabel1155 (p : Nat×Nat) where
  start : Nat
  stop : Nat
  len : Nat
  sb : start<1155
  fb : stop<1155
  lp : 0<len
  lb : len≤577
  step : (start+len)%1155=stop
  names : (min start stop,max start stop)=p

theorem each_shortLabel1155 (a b : Nat) (h : IsLabel a b) :
    Nonempty (ShortLabel1155 (a,b)) := by
  obtain ⟨l,u⟩ := h
  by_cases q : b-a≤577
  · refine ⟨⟨a,b,b-a,by omega,u,by omega,q,by omega,?_⟩⟩
    simp [Nat.min_eq_left (by omega : a≤b),Nat.max_eq_right (by omega : a≤b)]
  · refine ⟨⟨b,a,1155-(b-a),u,by omega,by omega,by omega,by omega,?_⟩⟩
    simp [Nat.min_eq_right (by omega : a≤b),Nat.max_eq_left (by omega : a≤b)]

def normalizedOther1155 (d e i : Nat) : Nat×Nat :=
  let j := (d+e)%2+2*i
  let a := unphase d e j
  let b := (a+e)%1155
  (min a b,max a b)

def labelMap1155 (t : Nat) (f : Bool) (p : Nat×Nat) : Nat×Nat := labelAct t f p.1 p.2

theorem labelMap_sort1155 (t : Nat) (f : Bool) (a b : Nat) :
    labelMap1155 t f (min a b,max a b)=
    (min (SymIx t f a) (SymIx t f b),max (SymIx t f a) (SymIx t f b)) := by
  by_cases h : a≤b
  · simp only [Nat.min_eq_left h,Nat.max_eq_right h,labelMap1155,labelAct]
  · have H : b≤a := by omega
    simp only [Nat.min_eq_right H,Nat.max_eq_left H,labelMap1155,labelAct,Nat.min_comm (SymIx t f b),Nat.max_comm (SymIx t f b)]

theorem normalize_short_labels1155 {A B : Nat×Nat} (a : ShortLabel1155 A) (b : ShortLabel1155 B) :
    ∃ (i t : Nat) (f : Bool), i<(1155-(a.len+b.len)%2)/2+1 ∧
      labelMap1155 t f A=(0,a.len) ∧ labelMap1155 t f B=normalizedOther1155 a.len b.len i := by
  let d := a.len
  let e := b.len
  let k := shift a.start b.start
  have db := a.lb
  have eb := b.lb
  have st := a.sb
  have kt : k<1155 := Nat.mod_lt _ (by decide)
  obtain ⟨i,ih,H⟩ := canonical_slot d e k db eb kt
  let j := (d+e)%2+2*i
  let r := unphase d e j
  change r=k∨r=reflection d e k at H
  have sorted (t : Nat) (f : Bool) (X : Nat×Nat) (u : ShortLabel1155 X) :
      labelMap1155 t f X=(min (SymIx t f u.start) (SymIx t f u.stop),
                         max (SymIx t f u.start) (SymIx t f u.stop)) :=
    (congrArg (labelMap1155 t f) u.names.symm).trans (labelMap_sort1155 t f _ _)
  rcases H with H|H
  · let t := 1155-a.start
    refine ⟨i,t,false,ih,?_,?_⟩
    · rw [sorted t false A a]
      have l : SymIx t false a.start=0 := by dsimp [SymIx,t];omega
      have u : SymIx t false a.stop=d := by
        have eq := a.step
        change (a.start+d)%1155=a.stop at eq
        rw [←eq]
        dsimp [SymIx,t]
        omega
      rw [l,u]
      simp [d]
    · rw [sorted t false B b]
      have l : SymIx t false b.start=k := by dsimp [SymIx,t,k,shift];omega
      have u : SymIx t false b.stop=(k+e)%1155 := by
        have eq := b.step
        change (b.start+e)%1155=b.stop at eq
        rw [←eq]
        dsimp [SymIx,t,k,shift]
        have := b.sb
        omega
      rw [l,u]
      change (min k ((k+e)%1155),max k ((k+e)%1155))=(min r ((r+e)%1155),max r ((r+e)%1155))
      rw [H]
  · let t := a.start+d
    refine ⟨i,t,true,ih,?_,?_⟩
    · rw [sorted t true A a]
      have l : SymIx t true a.start=d := by dsimp [SymIx,t];omega
      have u : SymIx t true a.stop=0 := by
        have eq := a.step
        change (a.start+d)%1155=a.stop at eq
        rw [←eq]
        dsimp [SymIx,t]
        omega
      rw [l,u]
      simp [d]
    · rw [sorted t true B b]
      have b0 := b.sb
      have l : SymIx t true b.stop=r := by
        have eq := b.step
        change (b.start+e)%1155=b.stop at eq
        rw [←eq,H]
        dsimp [SymIx,t,k,shift,reflection]
        omega
      have u : SymIx t true b.start=(r+e)%1155 := by
        rw [H,reflect_endpoint d e k db eb kt]
        dsimp [SymIx,t,k,shift]
        omega
      rw [l,u]
      change (min ((r+e)%1155) r,max ((r+e)%1155) r)=(min r ((r+e)%1155),max r ((r+e)%1155))
      rw [Nat.min_comm ((r+e)%1155),Nat.max_comm ((r+e)%1155)]

#print axioms normalize_short_labels1155
end N1155
