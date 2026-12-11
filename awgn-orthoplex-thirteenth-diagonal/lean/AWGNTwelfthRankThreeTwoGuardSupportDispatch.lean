import AWGNTwelfthRankThreeTwoGuardFullCircuitTerminal
import AWGNTwelfthRankThreeAllGuardCircuitTerminal

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (coordinates joinVectors CoordinateIndependent dot)

private theorem two_guard_prefix_not_all {a b z d : Nat}
    (V : Fin b→Fin d→R) (VI : CoordinateIndependent V) (X : Fin z→Fin d→R)
    (I : Fin (a+1)→Fin (b+z)) (Ii : Function.Injective I)
    (c : Fin (a+1)→R) (cp : ∀ i,0<c i)
    (cz : coordinates (fun i=>joinVectors V X (I i)) c=(fun _=>0)) :
    ∃ i j,I i=Fin.natAdd b j := by
  classical
  apply Classical.byContradiction
  intro no
  have supportPrefix (i : Fin (a+1)) : ∃ j,I i=Fin.castAdd z j := by
    have aux (k : Fin (b+z)) : I i=k→∃ j,I i=Fin.castAdd z j := by
      refine Fin.addCases (motive:=fun k=>I i=k→∃ j,I i=Fin.castAdd z j) ?_ ?_ k
      · exact fun j h=>⟨j,h⟩
      · exact fun j h=>(no ⟨i,j,h⟩).elim
    exact aux (I i) rfl
  let G := fun i=>Classical.choose (supportPrefix i)
  have g i : I i=Fin.castAdd z (G i) := Classical.choose_spec (supportPrefix i)
  have GI : Function.Injective G := fun i j e=>Ii ((g i).trans ((congrArg (Fin.castAdd z) e).trans (g j).symm))
  have indep := independent_injective_owner_subframe V VI G (fun _ _ e=>GI e)
  have eq : (fun i=>joinVectors V X (I i))=(fun i=>V (G i)) := by
    funext i
    rw [g i,joinVectors,Fin.addCases_left]
  rw [eq] at cz
  have contradiction := indep c (fun l=>congrFun cz l) 0
  have pos := cp 0
  grind only

def TenthLowFamilyLabelsSixResidual.rankThreeTwoGuardResidualCircuit {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+6)→R}
    (B : TenthLowFamilyLabelsSixResidual (f:=f) base ω v h)
    {Z : Nat→CentroidBlock m→Fin (n+6)→R} {s : Nat→R} {K : R}
    (P : TenthVariableSimplexFrameSixResidual (fun D=>D∈base) Z s K B.A ω v B.l) : Prop :=
  ∃ (z : Nat) (E : Fin z→Fin B.q),Function.Injective E ∧ (∀ i,(P.cov (E i)).pk.weight=0) ∧
    let D := joinVectors (fun i=>v (B.D i)) (fun i=>(P.cov (E i)).pk.val)
    ∃ (a : Nat) (I : Fin (a+1)→Fin (B.b+z)) (c : Fin (a+1)→R),
      1≤a ∧ a≤2 ∧ Function.Injective I ∧ (∀ i,0<c i) ∧ coordinates (fun i=>D (I i)) c=(fun _=>0) ∧
      (∀ i,CoordinateIndependent (fun j=>D (I (omitFamilyIndex i j)))) ∧
      (∀ j,(∀ i,I i≠j)→∀ i,dot (D (I i)) (D j)=0) ∧
      (∃ i j,I i=Fin.natAdd B.b j) ∧
      (a=2→∃ g,(∃ i,I i=Fin.castAdd z g) ∧ ∀ g',g'≠g→∀ i,I i≠Fin.castAdd z g')

set_option maxHeartbeats 13000000 in
theorem TenthLowFamilyLabelsSixResidual.rank_three_two_guard_dispatch {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+6)→R}
    (B : TenthLowFamilyLabelsSixResidual (f:=f) base ω v h) (ha : B.a=3) (hq : B.q=3) (hb : B.b=2)
    (rk : ∀ i j k,i≠j→i≠k→j≠k→(B.k i+B.k j)+B.k k=3)
    {Z : Nat→CentroidBlock m→Fin (n+6)→R} {s : Nat→R} {K : R}
    (P : TenthVariableSimplexFrameSixResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (dep : B.dependent P) (K0 : 0≤K) (sp : ∀ t,0<s t) (y : Fin f→Fin (n+6)→R)
    (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j)) :
    Nonempty (ThreeGroupSubtargetWitness (fun D=>D∈base) Z B.F) ∨
    Nonempty (StableGroupTargetWitness 2 (fun D=>D∈base) Z B.F) ∨ B.rankThreeTwoGuardResidualCircuit P := by
  classical
  obtain ⟨z,E,Ei,Ez,a,I,c,al,ah,Ii,cp,cz,bi,out,budget,whole⟩ := B.rank_three_guarded_active_circuit ha P dep y yl
  by_cases a3 : a=3
  · subst a
    obtain ⟨hit,zero,yz⟩ := whole rfl
    exact Or.inr (Or.inl (B.rank_three_two_guard_full_circuit_terminal hb hq rk P E Ei Ez I Ii hit c cp K0 sp y yl yz zero cz bi))
  by_cases a2 : a=2
  · subst a
    by_cases both : ∀ j : Fin B.b,∃ i,I i=Fin.castAdd z j
    · rcases B.rank_three_all_guard_circuit_terminal hq hb rk P E Ez I Ii both c cp K0 sp y yl cz bi with ed|ed
      · exact Or.inl ed
      · exact Or.inr (Or.inl ed)
    have some : ∃ j : Fin B.b,∃ i,I i=Fin.castAdd z j := by
      apply Classical.byContradiction
      intro no
      have M := budget B.b id (fun _ _ e=>e) (fun i j e=>no ⟨j,i,e⟩)
      omega
    obtain ⟨g,ig,eq⟩ := some
    have miss g' (diff : g'≠g) (i : Fin 3) : I i≠Fin.castAdd z g' := by
      intro e
      apply both
      intro j
      by_cases jg : j=g
      · subst j;exact ⟨ig,eq⟩
      · have jg' : j=g' := by
          apply Fin.ext
          have a:=j.isLt;have b:=g.isLt;have c:=g'.isLt
          have e₁ : j.val≠g.val := fun z=>jg (Fin.ext z)
          have e₂ : g'.val≠g.val := fun z=>diff (Fin.ext z)
          omega
        subst j;exact ⟨i,e⟩
    exact Or.inr (Or.inr ⟨z,E,Ei,Ez,2,I,c,al,by omega,Ii,cp,cz,bi,out,
      two_guard_prefix_not_all _ B.dd _ I Ii c cp cz,fun _=>⟨g,⟨ig,eq⟩,miss⟩⟩)
  exact Or.inr (Or.inr ⟨z,E,Ei,Ez,a,I,c,al,by omega,Ii,cp,cz,bi,out,
    two_guard_prefix_not_all _ B.dd _ I Ii c cp cz,fun e=>(a2 e).elim⟩)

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
