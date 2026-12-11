import AWGNFourteenthRankFourLoneGuardInitialUntilPairs
import AWGNFourteenthRankFourPureOpposedLoneGuard

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates CoordinateIndependent)

set_option maxHeartbeats 18000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.rank_four_lone_guard_initial_until_mixed_pair {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h) (hq : B.q=3) (hb : B.b=1) (hh : h=8)
    (count : base.length=h+f)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (y : Fin f→Fin (n+7)→R)
    (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j)) :
    (Nonempty (DependentSizedSubtargetWitness (B.q+B.b) (fun D=>D∈base) Z B.F (f+1)) ∨
      Nonempty (DependentSizedSubtargetWitness 3 (fun D=>D∈base) Z B.F (f+1)) ∨
      Nonempty (TwoMacroSubtargetWitness base Z B.F (f+1)) ∨ OneMacroTerminalSevenResidual base Z B.F (f+1)) ∨
    ∃ (i : Fin B.q) (d : Fin B.b) (r : R),0<r ∧ (P.cov i).pk.weight=0 ∧
      ∀ a,(P.cov i).pk.val a+r*v (B.D d) a=0 := by
  classical
  let V : Fin (B.q+(B.b+f))→Fin (n+7)→R :=
    Fin.addCases (fun i=>(P.cov i).pk.val) (Fin.addCases (fun i=>v (B.D i)) y)
  let g : Fin (B.q+(B.b+f))→R :=
    Fin.addCases (fun i=>(P.cov i).pk.weight) (Fin.addCases (fun _ : Fin B.b=>(0:R)) (fun _ : Fin f=>1))
  rcases B.rank_four_lone_guard_initial_until_pairs hq hb hh count P K0 sp y yl with direct|⟨I,c,Ii,Iz,cp,cz,bi,out⟩
  · rcases direct with d|d
    · exact Or.inl (Or.inl d)
    · exact Or.inl (Or.inr (Or.inr d))
  let d : Fin B.b := Fin.cast hb.symm (0:Fin 1)
  let G := Fin.natAdd B.q (Fin.castAdd f d)
  have which u : (∃ i : Fin B.q,I u=Fin.castAdd (B.b+f) i) ∨ I u=G := by
    have branch (a : Fin (B.q+(B.b+f))) : g a=0→(∃ i : Fin B.q,a=Fin.castAdd (B.b+f) i) ∨ a=G :=
      Fin.addCases (motive:=fun a=>g a=0→(∃ i : Fin B.q,a=Fin.castAdd (B.b+f) i) ∨ a=G)
        (fun a _=>Or.inl ⟨a,rfl⟩) (fun a=>Fin.addCases
          (motive:=fun a=>g (Fin.natAdd B.q a)=0→(∃ i : Fin B.q,Fin.natAdd B.q a=Fin.castAdd (B.b+f) i) ∨ Fin.natAdd B.q a=G)
          (fun a _=>Or.inr (congrArg (fun a : Fin B.b=>Fin.natAdd B.q (Fin.castAdd f a))
            (Fin.ext (by have b:=a.isLt;have c:=d.isLt;omega))))
          (fun a e=>by
            have q : (1:R)=0 := by simpa only [g,Fin.addCases_right] using e
            grind only) a) a
    exact branch _ (Iz u)
  obtain ⟨r,rp,rel⟩ := positive_two_support_opposed_ratio (fun a=>V (I a)) c cp cz
  rcases which 0 with ⟨i,ei⟩|e0 <;> rcases which 1 with ⟨j,ej⟩|e1
  · have ij : i≠j := fun e=>(by decide : (0:Fin 2)≠1) (Ii (ei.trans ((congrArg (Fin.castAdd (B.b+f)) e).trans ej.symm)))
    obtain ⟨k,ki,kj⟩ := find_third_fin_of_size_threeSevenResidual hq i j ij
    have er := B.three_tail_rank_exact count hq i j k ij (Ne.symm ki) (Ne.symm kj)
    have hc := B.height_count
    have iz : (P.cov i).pk.weight=0 := by simpa only [ei,g,Fin.addCases_left] using Iz 0
    have jz : (P.cov j).pk.weight=0 := by simpa only [ej,g,Fin.addCases_left] using Iz 1
    have opp a : (P.cov i).pk.val a+r*(P.cov j).pk.val a=0 := by simpa only [ei,ej,V,Fin.addCases_left] using rel a
    have notG u : I u≠G := by
      rcases (by decide : ∀ u : Fin 2,u=0 ∨ u=1) u with rfl|rfl
      · intro h
        have e := congrArg (fun i : Fin (B.q+(B.b+f))=>i.val) (ei.symm.trans h)
        change i.val=B.q+d.val at e
        have p:=i.isLt;omega
      · intro h
        have e := congrArg (fun i : Fin (B.q+(B.b+f))=>i.val) (ej.symm.trans h)
        change j.val=B.q+d.val at e
        have p:=j.isLt;omega
    have qg : dot (P.cov j).pk.val (v (B.D d))=0 := by
      simpa only [ej,G,V,Fin.addCases_left,Fin.addCases_right] using out G notG 1
    exact Or.inl (Or.inr (B.rank_four_pure_opposed_lone_guard i j k ij (Ne.symm ki) (Ne.symm kj)
      (by omega) d P iz jz r rp opp qg K0 sp y yl))
  · have iz : (P.cov i).pk.weight=0 := by simpa only [ei,g,Fin.addCases_left] using Iz 0
    exact Or.inr ⟨i,d,r,rp,iz,fun a=>by simpa only [ei,e1,G,V,Fin.addCases_left,Fin.addCases_right] using rel a⟩
  · have jz : (P.cov j).pk.weight=0 := by simpa only [ej,g,Fin.addCases_left] using Iz 1
    let u := (1:R)/r
    have up : 0<u := inverse_positive_of_positive _ rp
    have eq : u*r=1 := AwgnFieldToolkit.div_mul_cancel (by grind only)
    refine Or.inr ⟨j,d,u,up,jz,fun a=>?_⟩
    have e : v (B.D d) a+r*(P.cov j).pk.val a=0 := by
      simpa only [e0,ej,G,V,Fin.addCases_left,Fin.addCases_right] using rel a
    have e' := congrArg (fun x:R=>u*x) e
    grind only
  · exact False.elim ((by decide : (0:Fin 2)≠1) (Ii (e0.trans e1.symm)))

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
