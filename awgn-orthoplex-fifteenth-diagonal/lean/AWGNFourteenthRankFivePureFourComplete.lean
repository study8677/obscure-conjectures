import AWGNFourteenthFiveTailInitialRoutes
import AWGNFourteenthFourTailRankExact
import AWGNFourteenthRankFivePureFourInitialOpposed
import AWGNFourteenthRankFiveTripleWithRetainedTerminal

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates CoordinateIndependent)

private theorem find_last_of_three_in_four {q : Nat} (hq : q=4) (i j k : Fin q)
    (ij : i≠j) (ik : i≠k) (jk : j≠k) : ∃ l,l≠i ∧ l≠j ∧ l≠k := by
  subst q
  exact (by decide : ∀ i j k : Fin 4,i≠j→i≠k→j≠k→∃l,l≠i∧l≠j∧l≠k) i j k ij ik jk

private theorem find_two_unused_in_four {q : Nat} (hq : q=4) (i j : Fin q)
    (ij : i≠j) : ∃ k l,k≠i ∧ k≠j ∧ l≠i ∧ l≠j ∧ k≠l := by
  subst q
  exact (by decide : ∀ i j : Fin 4,i≠j→∃ k l,k≠i∧k≠j∧l≠i∧l≠j∧k≠l) i j ij

set_option maxHeartbeats 22000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.rank_five_pure_four_complete {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h) (hq : B.q=4) (hb : B.b=0) (hh : h=9)
    (count : base.length=h+f)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (y : Fin f→Fin (n+7)→R)
    (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j)) :
    Nonempty (DependentSizedSubtargetWitness (B.q+B.b) (fun D=>D∈base) Z B.F (f+2)) ∨
    Nonempty (DependentSizedSubtargetWitness 3 (fun D=>D∈base) Z B.F (f+2)) ∨
    Nonempty (TwoMacroSubtargetWitness base Z B.F (f+2)) := by
  classical
  have hc := B.height_count
  have ha : B.a=5 := by omega
  let V : Fin (B.q+(B.b+f))→Fin (n+7)→R :=
    Fin.addCases (fun i=>(P.cov i).pk.val) (Fin.addCases (fun i=>v (B.D i)) y)
  let g : Fin (B.q+(B.b+f))→R :=
    Fin.addCases (fun i=>(P.cov i).pk.weight) (Fin.addCases (fun _ : Fin B.b=>(0:R)) (fun _ : Fin f=>1))
  rcases B.five_tail_initial_routes ha P sp y yl with direct|⟨a,I,c,lo,hi,Ii,Iz,cp,cz,_,_,_⟩
  · exact Or.inl (by simpa only [show B.q+(B.b+f)-2=f+2 by omega] using direct)
  have onlyMacro u : ∃ i : Fin B.q,I u=Fin.castAdd (B.b+f) i := by
    have split (x : Fin (B.q+(B.b+f))) : g x=0→∃ i : Fin B.q,x=Fin.castAdd (B.b+f) i :=
      Fin.addCases (motive:=fun x=>g x=0→∃ i : Fin B.q,x=Fin.castAdd (B.b+f) i)
        (fun i _=>⟨i,rfl⟩) (fun z=>Fin.addCases
          (motive:=fun z=>g (Fin.natAdd B.q z)=0→∃ i : Fin B.q,Fin.natAdd B.q z=Fin.castAdd (B.b+f) i)
          (fun d _=>Fin.elim0 (Fin.cast hb d))
          (fun i z=>by
            have x : (1:R)=0 := by simpa only [g,Fin.addCases_right] using z
            grind only) z) x
    exact split (I u) (Iz u)
  let p u := Classical.choose (onlyMacro u)
  have pe u : I u=Fin.castAdd (B.b+f) (p u) := Classical.choose_spec (onlyMacro u)
  have pi : Function.Injective p := fun a b e=>Ii ((pe a).trans ((congrArg (Fin.castAdd (B.b+f)) e).trans (pe b).symm))
  have pv u : V (I u)=(P.cov (p u)).pk.val := by simp only [pe,V,Fin.addCases_left]
  have pz u : (P.cov (p u)).pk.weight=0 := by simpa only [pe,g,Fin.addCases_left] using Iz u
  have bal : coordinates (fun u=>(P.cov (p u)).pk.val) c=(fun _=>0) := (funext pv) ▸ cz
  rcases (show a=1 ∨ a=2 from by omega) with eq|eq <;> subst a
  · let i := p 0
    let j := p 1
    have ij : i≠j := fun e=>(by decide : (0:Fin 2)≠1) (pi e)
    obtain ⟨k,l,ki,kj,li,lj,kl⟩ := find_two_unused_in_four hq i j ij
    have rk := B.four_tail_rank_exact hq count i j k l ij (Ne.symm ki) (Ne.symm li) (Ne.symm kj) (Ne.symm lj) kl
    obtain ⟨r,rp,opp⟩ := positive_two_support_opposed_ratio (fun u=>(P.cov (p u)).pk.val) c cp bal
    exact Or.inr (B.rank_five_pure_four_initial_opposed i j k l ij (Ne.symm ki) (Ne.symm li) (Ne.symm kj) (Ne.symm lj) kl
      P y yl K0 sp (by omega) (pz 0) (pz 1) r rp opp)
  · let i := p 0
    let j := p 1
    let k := p 2
    have ij : i≠j := fun e=>(by decide : (0:Fin 3)≠1) (pi e)
    have ik : i≠k := fun e=>(by decide : (0:Fin 3)≠2) (pi e)
    have jk : j≠k := fun e=>(by decide : (1:Fin 3)≠2) (pi e)
    obtain ⟨l,li,lj,lk⟩ := find_last_of_three_in_four hq i j k ij ik jk
    have ne a : l≠p a := by
      rcases (by decide : ∀ a : Fin 3,a=0∨a=1∨a=2) a with rfl|rfl|rfl
      · exact li
      · exact lj
      · exact lk
    have rk := B.four_tail_rank_exact hq count i j k l ij ik (Ne.symm li) jk (Ne.symm lj) (Ne.symm lk)
    exact Or.inr (Or.inr (B.rank_five_triple_with_retained_terminal_seven P p pi pz c cp bal l ne (rk.trans ha) K0 sp y yl))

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
