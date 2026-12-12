import AWGNFourteenthRankThreeTriangleNormalized
import AWGNFourteenthRankThreeInitialTwoCoversOneGuardComplete
import AWGNFourteenthRankThreeInitialOneCoverTwoGuardsReduceToDisjointMixed
import AWGNFourteenthRankThreeDisjointTriangleAndMixedPairRetainedComplete
import AWGNFourteenthRankThreeTriangleShape
import AWGNFourteenthThreeTailRankExact
import AWGNFourteenthTwoRetainedTailPick
import AWGNFourteenthGuardTripleGeneralStage

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum CoordinateIndependent)

set_option maxHeartbeats 22000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.rank_three_initial_triangle_complete {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h) (hq : B.q=3) (hb : B.b=3) (ha : B.a=3)
    (count : base.length=h+f)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (y : Fin f→Fin (n+7)→R) (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j))
    (I : Fin 3→Fin (B.q+(B.b+f))) (Ii : Function.Injective I) (c : Fin 3→R) (cp : ∀ i,0<c i) :
    let V : Fin (B.q+(B.b+f))→Fin (n+7)→R := Fin.addCases
      (fun a=>(P.cov a).pk.val) (Fin.addCases (fun a=>v (B.D a)) y)
    let g : Fin (B.q+(B.b+f))→R := Fin.addCases
      (fun a=>(P.cov a).pk.weight) (Fin.addCases (fun _ : Fin B.b=>(0:R)) (fun _ : Fin f=>1))
    (∀ i,g (I i)=0) → coordinates (fun i=>V (I i)) c=(fun _=>0) →
    (∀ j,CoordinateIndependent (fun i=>V (I (omitFamilyIndex j i)))) →
    (∀ j,(∀ i,I i≠j)→∀ i,dot (V (I i)) (V j)=0) →
    Nonempty (DependentSizedSubtargetWitness 4 (fun D=>D∈base) Z B.F (2+f)) ∨
    Nonempty (DependentSizedSubtargetWitness 3 (fun D=>D∈base) Z B.F (2+f)) ∨
    Nonempty (DependentSizedSubtargetWitness 2 (fun D=>D∈base) Z B.F (2+f)) ∨
    Nonempty (TwoMacroSubtargetWitness base Z B.F (f+2)) := by
  intro V g Iz cz bas ort
  rcases B.rank_three_initial_triangle_normalized hq hb ha count P y yl I Ii c cp Iz cz bas ort with
    ⟨i,j,k,ij,ki,kj,rk,d,D,Di,Dd,iz,jz,tri,ind,qy,dy,qk,dk,qg,dg⟩ |
    ⟨i,k,l,ki,li,kl,rk,D,e,Di,De,iz,u,up,ab,dk,dl,dy,dg⟩
  · rcases B.rank_three_initial_two_covers_one_guard_complete P i j k ij ki kj d D Di Dd iz jz tri ind
      rk K0 sp y yl qy dy qk dk qg dg with win|win|win|win
    · exact Or.inl win
    · exact Or.inr (Or.inr (Or.inl win))
    · exact Or.inr (Or.inr (Or.inr win))
    · exact Or.inr (Or.inl win)
  · have dj a b : dot (v (B.D (D a))) (P.cov (twoRetainedOwners k l b)).pk.val=0 :=
      Fin.cases (motive:=fun b=>dot (v (B.D (D a))) (P.cov (twoRetainedOwners k l b)).pk.val=0)
        (dk a) (fun _=>dl a) b
    rcases B.rank_three_initial_one_cover_two_guards_reduce_to_disjoint_mixed i D Di e De k l ki li kl P y yl
      K0 sp rk iz u up ab dj dy dg with win|win|win|win|⟨m,mi,mz,r,rp,rel⟩
    · exact Or.inl win
    · exact Or.inr (Or.inr (Or.inl win))
    · exact Or.inr (Or.inr (Or.inr win))
    · exact Or.inr (Or.inl win)
    · have only {q : Nat} (hq : q=3) (i k l m : Fin q) (ki : k≠i) (li : l≠i) (kl : k≠l) (mi : m≠i) :
          m=k∨m=l := by
        subst q
        exact (by decide : ∀ i k l m : Fin 3,k≠i→l≠i→k≠l→m≠i→m=k∨m=l) i k l m ki li kl mi
      have route (m n' : Fin B.q) (mi : m≠i) (ni : n'≠i) (nm : n'≠m)
          (rank : (B.k i+B.k m)+B.k n'=3)
          (mz : (P.cov m).pk.weight=0) (ab' : ∀ a,(P.cov m).pk.val a+r*v (B.D e) a=0)
          (Gm : ∀ a,dot (v (B.D (D a))) (P.cov m).pk.val=0)
          (Gn : ∀ a,dot (v (B.D (D a))) (P.cov n').pk.val=0) :
          Nonempty (DependentSizedSubtargetWitness 3 (fun D=>D∈base) Z B.F (2+f)) ∨
          Nonempty (DependentSizedSubtargetWitness 2 (fun D=>D∈base) Z B.F (2+f)) ∨
          Nonempty (TwoMacroSubtargetWitness base Z B.F (f+2)) := by
        rcases B.rank_three_disjoint_triangle_and_mixed_pair_retained_complete i m n' (Ne.symm mi) D Di e De ni nm
          P y yl K0 sp rank iz u up ab Gm Gn dy dg mz r rp ab' with win|win|win
        · exact Or.inl (by simpa only [Nat.add_comm f 2] using win)
        · exact Or.inr (Or.inl win)
        · exact Or.inr (Or.inr win)
      rcases only hq i k l m ki li kl mi with mk|ml
      ·  rw [mk] at mz rel; exact Or.inr (route k l ki li (Ne.symm kl) (by omega) mz rel dk dl)
      ·  rw [ml] at mz rel; exact Or.inr (route l k li ki kl (by omega) mz rel dl dk)

end AwgnCompletion
open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for ax in ←Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains ax do
          throwError m!"unexpected axiom {ax} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
