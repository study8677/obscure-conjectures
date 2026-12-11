import AWGNFourteenthThreeLowPureRoutesSevenResidual
import AWGNFourteenthRankFourLoneGuardFullRoute
import AWGNFourteenthRankFourTripleWithLoneGuardTerminal
import AWGNFourteenthRankFourLoneGuardTriangleClosed
import AWGNContainedFullCircuitReindex
import AWGNFourteenthTwoPairsOneGuardCircuitDispatch

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates CoordinateIndependent)

set_option maxHeartbeats 23000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.rank_four_lone_guard_initial_until_pairs {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h) (hq : B.q=3) (hb : B.b=1) (hh : h=8)
    (count : base.length=h+f)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (y : Fin f→Fin (n+7)→R)
    (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j)) :
    let V : Fin (B.q+(B.b+f))→Fin (n+7)→R :=
      Fin.addCases (fun i=>(P.cov i).pk.val) (Fin.addCases (fun i=>v (B.D i)) y)
    let g : Fin (B.q+(B.b+f))→R :=
      Fin.addCases (fun i=>(P.cov i).pk.weight) (Fin.addCases (fun _ : Fin B.b=>(0:R)) (fun _ : Fin f=>1))
    (Nonempty (DependentSizedSubtargetWitness (B.q+B.b) (fun D=>D∈base) Z B.F (f+1)) ∨
      Nonempty (TwoMacroSubtargetWitness base Z B.F (f+1)) ∨ OneMacroTerminalSevenResidual base Z B.F (f+1)) ∨
    ∃ (I : Fin 2→Fin (B.q+(B.b+f))) (c : Fin 2→R),Function.Injective I ∧ (∀ i,g (I i)=0) ∧
      (∀ i,0<c i) ∧ coordinates (fun i=>V (I i)) c=(fun _=>0) ∧
      (∀ j,CoordinateIndependent (fun i=>V (I (omitFamilyIndex j i)))) ∧
      (∀ j,(∀ i,I i≠j)→∀ i,dot (V (I i)) (V j)=0) := by
  intro V g
  classical
  rcases B.height_eight_three_macro_lone_guard_initial_routes hq hb hh P sp y yl with direct|⟨a,I,c,lo,hi,Ii,Iz,cp,cz,bi,out,_⟩
  · exact Or.inl (Or.inl direct)
  rcases (show a=1 ∨ a=2 ∨ a=3 from by omega) with eq|eq|eq <;> subst a
  · exact Or.inr ⟨I,c,Ii,Iz,cp,cz,bi,out⟩
  · let d0 : Fin B.b := Fin.cast hb.symm (0:Fin 1)
    let gd := Fin.natAdd B.q (Fin.castAdd f d0)
    have which u : (∃ i : Fin B.q,I u=Fin.castAdd (B.b+f) i) ∨ I u=gd := by
      have branch (a : Fin (B.q+(B.b+f))) : g a=0→(∃ i : Fin B.q,a=Fin.castAdd (B.b+f) i) ∨ a=gd :=
        Fin.addCases (motive:=fun a=>g a=0→(∃ i : Fin B.q,a=Fin.castAdd (B.b+f) i) ∨ a=gd)
          (fun a _=>Or.inl ⟨a,rfl⟩) (fun a=>Fin.addCases
            (motive:=fun a=>g (Fin.natAdd B.q a)=0→(∃ i : Fin B.q,Fin.natAdd B.q a=Fin.castAdd (B.b+f) i) ∨ Fin.natAdd B.q a=gd)
            (fun a _=>Or.inr (congrArg (fun a : Fin B.b=>Fin.natAdd B.q (Fin.castAdd f a))
              (Fin.ext (by have b:=a.isLt;have c:=d0.isLt;omega))))
            (fun a e=>by
              have q : (1:R)=0 := by simpa only [g,Fin.addCases_right] using e
              grind only) a) a
      exact branch _ (Iz u)
    by_cases has : ∃ u,I u=gd
    · obtain ⟨u,hu⟩ := has
      let m := omitFamilyIndex u
      have cv l : ∃ i : Fin B.q,I (m l)=Fin.castAdd (B.b+f) i := by
        rcases which (m l) with h|h
        · exact h
        · exact (omitFamilyIndex_not u l (Ii (h.trans hu.symm))).elim
      let p a := Classical.choose (cv a)
      have pe a : I (m a)=Fin.castAdd (B.b+f) (p a) := Classical.choose_spec (cv a)
      have pj : p 0≠p 1 := fun e=>(by decide : (0:Fin 2)≠1) (omitFamilyIndex_inj u
        (Ii ((pe 0).trans ((congrArg (Fin.castAdd (B.b+f)) e).trans (pe 1).symm))))
      let i := p 0
      let j := p 1
      obtain ⟨k,ki,kj⟩ := find_third_fin_of_size_threeSevenResidual hq i j pj
      let Id := B.twoPairsOneGuardIndices d0 i j
      have inc a : ∃ l,Id l=I a := by
        have all : a=m 0 ∨ a=m 1 ∨ a=u := by
          have n := omitFamilyIndex_covers u
          by_cases e : a=u
          · exact Or.inr (Or.inr e)
          · obtain ⟨l,hl⟩ := (n a).resolve_left e
            rcases (by decide : ∀ l : Fin 2,l=0 ∨ l=1) l with rfl|rfl
            · exact Or.inl hl
            · exact Or.inr (Or.inl hl)
        rcases all with rfl|rfl|rfl
        · exact ⟨0,(pe 0).symm⟩
        · exact ⟨1,(pe 1).symm⟩
        · exact ⟨2,hu.symm⟩
      obtain ⟨cov,w,wp,wz,wi⟩ := contained_full_circuit_reindex V I Id Ii inc c cp cz bi
      have e0 : V (Id 0)=(P.cov i).pk.val := by
        simp only [Id,FourteenthLowFamilyLabelsSevenResidual.twoPairsOneGuardIndices,Fin.cases_zero,V,Fin.addCases_left]
      have e1 : V (Id 1)=(P.cov j).pk.val := by
        change V (Id ((0:Fin 2).succ))=_
        simp only [Id,FourteenthLowFamilyLabelsSevenResidual.twoPairsOneGuardIndices,Fin.cases_succ,Fin.cases_zero,V,Fin.addCases_left]
      have e2 : V (Id 2)=v (B.D d0) := by
        change V (Id ((0:Fin 1).succ.succ))=_
        simp only [Id,FourteenthLowFamilyLabelsSevenResidual.twoPairsOneGuardIndices,Fin.cases_succ,V,Fin.addCases_right,Fin.addCases_left]
      have iz : (P.cov i).pk.weight=0 := by
        obtain ⟨k,e⟩ := cov 0
        have h := Iz k
        rw [e] at h
        simpa only [Id,FourteenthLowFamilyLabelsSevenResidual.twoPairsOneGuardIndices,Fin.cases_zero,g,Fin.addCases_left] using h
      have jz : (P.cov j).pk.weight=0 := by
        obtain ⟨k,e⟩ := cov 1
        have h := Iz k
        rw [e] at h
        change g (Id ((0:Fin 2).succ))=0 at h
        simpa only [Id,FourteenthLowFamilyLabelsSevenResidual.twoPairsOneGuardIndices,Fin.cases_succ,Fin.cases_zero,g,Fin.addCases_left] using h
      have tri : PositiveTripleCancellation (P.cov i).pk.val (P.cov j).pk.val (v (B.D d0)) := by
        refine ⟨w 0,w 1,w 2,wp 0,wp 1,wp 2,fun a=>?_⟩
        have h := congrFun wz a
        rw [awgn_coordinates_three,e0,e1,e2] at h
        grind only
      have ei : CoordinateIndependent (Fin.cases (P.cov j).pk.val (fun _ : Fin 1=>v (B.D d0))) := by
        have r : (fun a : Fin 2=>V (Id a.succ))=Fin.cases (P.cov j).pk.val (fun _ : Fin 1=>v (B.D d0)) := by
          funext a
          rcases (by decide : ∀ a : Fin 2,a=0 ∨ a=1) a with rfl|rfl
          · exact e1
          · exact e2
        exact r ▸ wi
      have er := B.three_tail_rank_exact count hq i j k pj (Ne.symm ki) (Ne.symm kj)
      have hc := B.height_count
      exact Or.inl (Or.inr (B.rank_four_lone_guard_triangle_terminal P i j k pj (Ne.symm ki) (Ne.symm kj)
        (by omega) d0 iz jz tri ei K0 sp y yl))
    · have cv u : ∃ i : Fin B.q,I u=Fin.castAdd (B.b+f) i := by
        rcases which u with h|h
        · exact h
        · exact (has ⟨u,h⟩).elim
      let p u := Classical.choose (cv u)
      have pe u : I u=Fin.castAdd (B.b+f) (p u) := Classical.choose_spec (cv u)
      have pi : Function.Injective p := fun a b e=>Ii ((pe a).trans ((congrArg (Fin.castAdd (B.b+f)) e).trans (pe b).symm))
      have pz u : (P.cov (p u)).pk.weight=0 := by simpa only [pe,g,Fin.addCases_left] using Iz u
      have pv u : V (I u)=(P.cov (p u)).pk.val := by simp only [pe,V,Fin.addCases_left]
      have nz : coordinates (fun u=>(P.cov (p u)).pk.val) c=(fun _=>0) := (funext pv) ▸ cz
      have no a : I a≠gd := fun h=>has ⟨a,h⟩
      have go u : dot (P.cov (p u)).pk.val (v (B.D d0))=0 := by
        have e := out gd no u
        change dot (V (I u)) (V gd)=0 at e
        rw [pv] at e
        simpa only [gd,V,Fin.addCases_right,Fin.addCases_left] using e
      have rk := B.three_tail_rank_exact count hq (p 0) (p 1) (p 2)
        (fun e=>(by decide : (0:Fin 3)≠1) (pi e))
        (fun e=>(by decide : (0:Fin 3)≠2) (pi e)) (fun e=>(by decide : (1:Fin 3)≠2) (pi e))
      have hc := B.height_count
      exact Or.inl (Or.inr (Or.inr (B.rank_four_triple_with_lone_guard_terminal_seven P p pi pz c cp nz d0 go
        (by omega) K0 sp y yl)))
  · exact Or.inl (Or.inr (Or.inr (B.rank_four_lone_guard_full_route hq hb hh count P K0 sp y yl I c Ii Iz cp cz bi)))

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
