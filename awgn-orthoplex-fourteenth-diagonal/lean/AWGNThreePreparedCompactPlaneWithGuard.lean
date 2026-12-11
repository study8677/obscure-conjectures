import AWGNCompactNormalDimensionNoGuards
import AWGNFinitePositiveCircuitReindex

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates CoordinateIndependent)

set_option maxHeartbeats 12500000 in
theorem three_prepared_compact_plane_with_guard {n f : Nat}
    (N : Fin n→Fin (n+2)→R) (Ni : CoordinateIndependent N)
    (U Q : Nat→Fin (3+f)→Fin (n+2)→R) (K : R)
    (w : Nat→Fin (3+f)→R) (g : Fin (3+f)→R) (v : Fin (3+f)→Fin (n+2)→R)
    (ort : ∀ a j,dot (N j) (v a)=0) (wp : ∀ t j,0<w t j)
    (nz : ∀ j,g j=0→∃ k,v j k≠0)
    (wl : ∀ i,RealConverges (fun t=>w t i) (g i))
    (vl : ∀ i j,RealConverges (fun t=>w t i*Q t i j) (v i j))
    (rel : ∀ i j,i≠j→RelativeScoreTail (fun t=>dot (U t i) (U t j)) (fun t=>dot (Q t i) (Q t j)) K)
    (finite : ∀ j : Fin f,g (Fin.natAdd 3 j)=1) :
    let v0 := fun j : Fin 3=>v (Fin.castAdd f j)
    HasTargetDotEdges (f+1) U ∨
    (∃ i j : Fin 3,i≠j ∧ g (Fin.castAdd f i)=0 ∧ g (Fin.castAdd f j)=0 ∧
        ∃ a : R,0<a ∧ (∀ k,v0 i k+a*v0 j k=0) ∧
        (∀ q,q≠i→q≠j→dot (v0 i) (v0 q)=0 ∧ dot (v0 j) (v0 q)=0) ∧
        (∀ q : Fin f,dot (v0 i) (v (Fin.natAdd 3 q))=0 ∧ dot (v0 j) (v (Fin.natAdd 3 q))=0)) ∨
    ((∀ i : Fin 3,g (Fin.castAdd f i)=0) ∧
      (∃ c : Fin 3→R,(∀ i,0<c i) ∧ coordinates v0 c=(fun _=>0) ∧
        CoordinateIndependent (fun i : Fin 2=>v0 i.succ)) ∧
      ∀ (i : Fin 3) (j : Fin f),dot (v0 i) (v (Fin.natAdd 3 j))=0) := by
  intro v0
  classical
  rcases compact_normal_dimension_no_guards (d:=2) N Ni U Q K w g v ort wp nz wl vl rel with done|⟨a,I,c,lo,hi,Ii,Iz,cp,cz,bas,out,_⟩
  · exact Or.inl (by simpa only [show 3+f-2=f+1 by omega] using done)
  have lim0 (i : Fin (a+1)) : (I i).val<3 := by
    let M := fun j : Fin (3+f)=>g j=0→j.val<3
    have every j : M j := by
      refine Fin.addCases (motive:=M) ?_ ?_ j
      · intro j _
        exact j.isLt
      · intro j e
        change g (Fin.natAdd 3 j)=0 at e
        have q := finite j
        grind only
    exact every _ (Iz i)
  let J (i : Fin (a+1)) : Fin 3 := ⟨(I i).val,lim0 i⟩
  have eq i : I i=Fin.castAdd f (J i) := Fin.ext rfl
  have Ji : Function.Injective J := fun i j e=>Ii ((eq i).trans ((congrArg (Fin.castAdd f) e).trans (eq j).symm))
  by_cases one : a=1
  · subst a
    let i := J 0
    let j := J 1
    have ij : i≠j := fun e=>(by decide : (0:Fin 2)≠1) (Ji e)
    have iz := Iz 0
    have jz := Iz 1
    rw [eq] at iz jz
    let a := c 1/c 0
    have ap : 0<a := (dual_positive_quantities_nonzero _ _ (cp 1) (cp 0)).2.2.2
    have apart (q : Fin 3) (ni : q≠i) (nj : q≠j) t : I t≠Fin.castAdd f q := by
      rw [eq]
      intro e
      have v := congrArg Fin.val e
      have x : J t=q := Fin.ext v
      refine Fin.cases (motive:=fun t=>J t=q→False) (fun e=>ni e.symm) ?_ t x
      intro u e
      have r : u=0 := Fin.ext (by have h:=u.isLt;omega)
      subst u
      exact nj e.symm
    have compactOrth (q : Fin 3) (ni : q≠i) (nj : q≠j) : dot (v0 i) (v0 q)=0 ∧ dot (v0 j) (v0 q)=0 := by
      have o0 := out (Fin.castAdd f q) (apart q ni nj) 0
      have o1 := out (Fin.castAdd f q) (apart q ni nj) 1
      exact ⟨by simpa only [eq,v0,i] using o0,by simpa only [eq,v0,j] using o1⟩
    have finiteOrth (q : Fin f) : dot (v0 i) (v (Fin.natAdd 3 q))=0 ∧ dot (v0 j) (v (Fin.natAdd 3 q))=0 := by
      have sep k : I k≠Fin.natAdd 3 q := by
        intro e
        have h := congrArg Fin.val e
        have b := lim0 k
        change (I k).val=3+q.val at h
        omega
      exact ⟨by simpa only [eq,v0,i] using out _ sep 0,by simpa only [eq,v0,j] using out _ sep 1⟩
    refine Or.inr (Or.inl ⟨i,j,ij,iz,jz,a,ap,?_,compactOrth,finiteOrth⟩)
    intro k
    have C := congrFun cz k
    change AwgnFieldProjection.finSum (fun i=>c i*v (I i) k)=0 at C
    rw [AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_succ,
      AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero,eq,eq] at C
    have n : c 0≠0 := by have p:=cp 0;grind only
    have h := AwgnFieldToolkit.div_mul_cancel (a:=c 1) n
    change a*c 0=c 1 at h
    have l := AwgnFieldToolkit.div_mul_cancel (a:=(1:R)) n
    change c 0*v0 i k+c 1*v0 j k=0 at C
    have z := congrArg (fun x:R=>x*(1/c 0)) C
    grind only
  have a2 : a=2 := by omega
  subst a
  have sur := fin_self_injection_surjective J Ji
  let p i := Classical.choose (sur i)
  have pp i : J (p i)=i := Classical.choose_spec (sur i)
  have pi : Function.Injective p := fun i j e=>(pp i).symm.trans ((congrArg J e).trans (pp j))
  have hx i : I (p i)=Fin.castAdd f i := (eq (p i)).trans (congrArg (Fin.castAdd f) (pp i))
  have r := positive_circuit_reindex (fun i=>v (I i)) c cp cz bas p pi
  refine Or.inr (Or.inr ⟨?_,?_,?_⟩)
  · intro i
    simpa only [hx] using Iz (p i)
  · simpa only [hx,v0] using r
  · intro i j
    have sep k : I k≠Fin.natAdd 3 j := by
      intro q
      have w := congrArg Fin.val q
      have p := lim0 k
      change (I k).val=3+j.val at w
      omega
    simpa only [hx,v0] using out _ sep (p i)

end AwgnCompletion
open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for ax in ← Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains ax do
          throwError m!"unexpected axiom {ax} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
