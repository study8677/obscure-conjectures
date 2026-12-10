import AWGNEighthRegularSpanningSelector
import AWGNPhysicalPairSingletonOwnerUnion

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt)

theorem fin3_trichotomy (i : Fin 3) : i=0 ∨ i=1 ∨ i=2 := by
  refine Fin.cases (Or.inl rfl) (fun j=>?_ ) i
  refine Fin.cases (Or.inr (Or.inl rfl)) (fun l=>?_ ) j
  have H : l.succ.succ=(2:Fin 3) := Fin.ext (by have Q:=l.isLt;change l.val+1+1=2;omega)
  exact Or.inr (Or.inr H)

set_option maxHeartbeats 1100000 in
theorem fin3_finsum_of_three_distinct (f : Fin 3→R) (i j k : Fin 3)
    (ij : i≠j) (ik : i≠k) (jk : j≠k) :
    finSum f=f i+f j+f k := by
  rw [AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_succ,
    AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size]
  rcases fin3_trichotomy i with rfl|rfl|rfl <;>
    rcases fin3_trichotomy j with rfl|rfl|rfl <;>
    rcases fin3_trichotomy k with rfl|rfl|rfl <;> grind only

set_option maxHeartbeats 3100000 in
theorem three_regular_polar_proper_support_census {d : Nat}
    (V : Fin 3→Fin d→R) (VI : CoordinateIndependent V) (c : Fin 3→R)
    (c0 : ∀ i,0≤c i) (nz : ∃ i,0<c i) (z : ∃ i,c i=0)
    (splitOrth : ∀ i j,c i=0→0<c j→dot (V i) (V j)=0) :
    ∃ a b : Nat, a+b=3 ∧ 0<a ∧ 0<b ∧
    ∃ A : Fin a→Fin 3,∃ B : Fin b→Fin 3,
      (∀ i j,A i=A j→i=j) ∧ (∀ i j,B i=B j→i=j) ∧ (∀ i j,A i≠B j) ∧
      (∀ i,0<c (A i)) ∧ (∀ i,c (B i)=0) ∧
      (∀ i, (∃ j,i=A j) ∨ ∃ j,i=B j) ∧
      CoordinateIndependent (fun i=>V (A i)) ∧ CoordinateIndependent (fun i=>V (B i)) ∧
      (∀ i j,dot (V (B j)) (V (A i))=0) ∧ coordinates V c=coordinates (fun i=>V (A i)) (fun i=>c (A i)) := by
  obtain ⟨i,ip⟩ := nz
  obtain ⟨j,jz⟩ := z
  have ij : i≠j := fun h=>by rw [h,jz] at ip;grind only
  have vv : i.val≠j.val := fun h=>ij (Fin.ext h)
  let k : Fin 3 := ⟨3-i.val-j.val,by have a:=i.isLt;have b:=j.isLt;omega⟩
  have ik : i≠k := by
    intro e
    have q:=congrArg Fin.val e
    change i.val=3-i.val-j.val at q
    have a:=i.isLt
    have b:=j.isLt
    omega
  have jk : j≠k := by
    intro e
    have q:=congrArg Fin.val e
    change j.val=3-i.val-j.val at q
    have a:=i.isLt
    have b:=j.isLt
    omega
  have cover l : l=i ∨ l=j ∨ l=k := by
    by_cases li : l=i
    · exact Or.inl li
    by_cases lj : l=j
    · exact Or.inr (Or.inl lj)
    right;right
    apply Fin.ext
    have a:=i.isLt
    have b:=j.isLt
    have q:=l.isLt
    have li' : l.val≠i.val := fun h=>li (Fin.ext h)
    have lj' : l.val≠j.val := fun h=>lj (Fin.ext h)
    change l.val=3-i.val-j.val
    omega
  have inj2 (u v : Fin 3) (ne : u≠v) :
      ∀ a b : Fin 2,Fin.cases (motive:=fun _=>Fin 3) u (fun _ : Fin 1=>v) a=Fin.cases (motive:=fun _=>Fin 3) u (fun _ : Fin 1=>v) b→a=b := by
    have two (a : Fin 2) : a=0 ∨ a=1 := by
      refine Fin.cases (Or.inl rfl) (fun j=>?_ ) a
      right
      exact Fin.ext (by have H:=j.isLt;change j.val+1=1;omega)
    intro a b h
    rcases two a with rfl|rfl <;> rcases two b with rfl|rfl
    · rfl
    · exact False.elim (ne h)
    · exact False.elim (ne h.symm)
    · rfl
  by_cases kp : 0<c k
  · let A : Fin 2→Fin 3 := Fin.cases i (fun _=>k)
    let B : Fin 1→Fin 3 := fun _=>j
    have Ai a b := inj2 i k ik a b
    have Bi (a b : Fin 1) (_ : B a=B b) := Subsingleton.elim a b
    have ap a : 0<c (A a) := Fin.cases ip (fun _=>kp) a
    refine ⟨2,1,rfl,by omega,by omega,A,B,Ai,Bi,?_,ap,(fun _=>jz),?_,
      independent_injective_owner_subframe V VI A Ai,independent_injective_owner_subframe V VI B Bi,?_,?_⟩
    · intro u v
      exact Fin.cases ij (fun _=>Ne.symm jk) u
    · intro l
      rcases cover l with h|h|h
      · exact Or.inl ⟨0,h⟩
      · exact Or.inr ⟨0,h⟩
      · exact Or.inl ⟨1,h⟩
    · exact fun u v=>splitOrth (B v) (A u) jz (ap u)
    · funext l
      change finSum (fun s=>c s*V s l)=finSum (fun s=>c (A s)*V (A s) l)
      rw [fin3_finsum_of_three_distinct _ i j k ij ik jk]
      rw [AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_succ,
          AwgnFieldProjection.finSum_zero_size]
      change c i*V i l+c j*V j l+c k*V k l=c i*V i l+(c k*V k l+0)
      rw [jz]
      grind only
  · have kz : c k=0 := by have Q:=c0 k;grind only
    let A : Fin 1→Fin 3 := fun _=>i
    let B : Fin 2→Fin 3 := Fin.cases j (fun _=>k)
    have Ai (a b : Fin 1) (_ : A a=A b) := Subsingleton.elim a b
    have Bi a b := inj2 j k jk a b
    have bp a : c (B a)=0 := Fin.cases jz (fun _=>kz) a
    refine ⟨1,2,rfl,by omega,by omega,A,B,Ai,Bi,?_,(fun _=>ip),bp,?_,
      independent_injective_owner_subframe V VI A Ai,independent_injective_owner_subframe V VI B Bi,?_,?_⟩
    · intro u v
      exact Fin.cases ij (fun _=>ik) v
    · intro l
      rcases cover l with h|h|h
      · exact Or.inl ⟨0,h⟩
      · exact Or.inr ⟨0,h⟩
      · exact Or.inr ⟨1,h⟩
    · exact fun u v=>splitOrth (B v) (A u) (bp v) ip
    · funext l
      change finSum (fun s=>c s*V s l)=finSum (fun s=>c (A s)*V (A s) l)
      rw [fin3_finsum_of_three_distinct _ i j k ij ik jk,
        AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size]
      change c i*V i l+c j*V j l+c k*V k l=c i*V i l+0
      rw [jz,kz]
      grind only

end AwgnCompletion
open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for a in ← Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains a do
          throwError m!"unexpected axiom {a} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
