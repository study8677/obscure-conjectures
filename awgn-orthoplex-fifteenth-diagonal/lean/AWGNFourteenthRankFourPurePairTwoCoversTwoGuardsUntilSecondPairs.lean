import AWGNPlaneTriangleAllGuardsNormalizeGeneral
import AWGNFourteenthRankFourPurePairAllGuardsPlane
import AWGNFourteenthRankFourPureThenHeadGuardWithCoverGuardLine
import AWGNFourteenthRankFourMixedPairLoneGuardComplete
import AWGNFourteenthRankFourFourCoversInitialBothGuards
import AWGNFourteenthRankFourPureThenHeadAllGuardsTwoRetainedFullSpan
import AWGNFourteenthFourTailPureSecondaryNoTwoGuardsOutside
import AWGNContainedFullCircuitReindex
import AWGNFourteenthFourTailRankExact

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates CoordinateIndependent)

private theorem rank_four_pure_pair_other_two {q : Nat} (hq : q=4) (i j : Fin q) :
    ∃ k l,k≠i ∧ k≠j ∧ l≠i ∧ l≠j ∧ k≠l := by
  subst q
  exact (by decide : ∀ i j : Fin 4,∃ k l,k≠i ∧ k≠j ∧ l≠i ∧ l≠j ∧ k≠l) i j

set_option maxHeartbeats 22000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.rank_four_pure_pair_two_covers_two_guards_until_second_pairs {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h)
    (i j : Fin B.q) (ij : i≠j) (hq : B.q=4) (hb : B.b=2) (ha : B.a=4) (count : base.length=h+f)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (y : Fin f→Fin (n+7)→R) (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j))
    (K0 : 0≤K) (sp : ∀ t,0<s t)
    (iz : (P.cov i).pk.weight=0) (jz : (P.cov j).pk.weight=0) (u : R) (up : 0<u)
    (ab : ∀ a,(P.cov i).pk.val a+u*(P.cov j).pk.val a=0)
    (qg : ∀ d,dot (P.cov j).pk.val (v (B.D d))=0) :
    Nonempty (DependentSizedSubtargetWitness 5 (fun D=>D∈base) Z B.F (3+f)) ∨
    Nonempty (DependentSizedSubtargetWitness 4 (fun D=>D∈base) Z B.F (3+f)) ∨
    Nonempty (DependentSizedSubtargetWitness 3 (fun D=>D∈base) Z B.F (3+f)) ∨
    ∃ (I : Fin 2→Fin B.q),Function.Injective I ∧ (∀ a,I a≠i) ∧ (∀ a,I a≠j) ∧
      ∃ H : FourteenthOpposedInitialBlendSevenResidual B i j P y,
        ∃ σ : Nat→Nat,∃ _ss : AwgnBisection.StrictSteps σ,
          ∃ X : HistoricalCompactOn ((H.stageAfter sp 0).castSites (by omega :
            (B.k i+1)+(B.k j+1)=(B.k i+B.k j+1)+1)) P.W0 ω v σ,
            let V : Fin (3+(B.b+f))→Fin (n+7)→R := Fin.addCases
              (Fin.cases X.val (fun a=>(P.cov (I a)).pk.val)) (Fin.addCases (fun d=>v (B.D d)) y)
            let w : Fin (3+(B.b+f))→R := Fin.addCases (Fin.cases X.weight (fun a=>(P.cov (I a)).pk.weight))
              (Fin.addCases (fun _ : Fin B.b=>(0:R)) (fun _ : Fin f=>1))
            ∃ (J : Fin 2→Fin (3+(B.b+f))) (c : Fin 2→R),Function.Injective J ∧
              (∀ a,w (J a)=0) ∧ (∀ a,0<c a) ∧ coordinates (fun a=>V (J a)) c=(fun _=>0) ∧
              (∀ j,(∀ a,J a≠j)→∀ a,dot (V (J a)) (V j)=0) := by
  obtain ⟨k,l,ki,kj,li,lj,kl⟩ := rank_four_pure_pair_other_two hq i j
  let I := twoRetainedOwners k l
  let pick := twoRetainedTailPick B.k k l
  have Ii := twoRetainedOwners_injective kl
  have hi a : I a≠i := Fin.cases (motive:=fun a=>I a≠i) ki (fun _=>li) a
  have hj a : I a≠j := Fin.cases (motive:=fun a=>I a≠j) kj (fun _=>lj) a
  have rank := (B.four_tail_rank_exact hq count i j k l ij (Ne.symm ki) (Ne.symm li) (Ne.symm kj) (Ne.symm lj) kl).trans ha
  rcases B.rank_four_pure_pair_all_guards_plane i j ij I Ii hi hj pick (B.two_retained_tail_pick_independent k l kl)
    P y yl K0 sp (by omega) iz jz u up ab qg with win|⟨H,σ,ss,X,a,J,c,alo,ahi,Ji,cz,cp,bal,ind,ext,full⟩
  · exact Or.inl (by simpa only [hb,show 3+(2+f)-2=3+f by omega] using win)
  · have arc : a=1∨a=2 := by omega
    rcases arc with rfl|rfl
    · exact Or.inr (Or.inr (Or.inr ⟨I,Ii,hi,hj,H,σ,ss,X,J,c,Ji,cz,cp,bal,ext⟩))
    · let V : Fin (3+(B.b+f))→Fin (n+7)→R := Fin.addCases
          (Fin.cases X.val (fun a=>(P.cov (I a)).pk.val)) (Fin.addCases (fun d=>v (B.D d)) y)
      let w : Fin (3+(B.b+f))→R := Fin.addCases (Fin.cases X.weight (fun a=>(P.cov (I a)).pk.weight))
          (Fin.addCases (fun _ : Fin B.b=>(0:R)) (fun _ : Fin f=>1))
      let T : Fin 5→Fin (3+(B.b+f)) := Fin.castLE (by omega)
      have Ti : Function.Injective T := fun _ _ eq=>Fin.ext (congrArg (fun a : Fin (3+(B.b+f))=>a.val) eq)
      let G (z : Fin B.b) := Fin.natAdd 3 (Fin.castAdd f z)
      let Fa (a : Fin f) := Fin.natAdd 3 (Fin.natAdd B.b a)
      have td (z : Fin 2) : T (Fin.natAdd 3 z)=G (Fin.cast hb.symm z) := Fin.ext rfl
      have tV (z : Fin 2) : V (T (Fin.natAdd 3 z))=v (B.D (Fin.cast hb.symm z)) := by
        rw [td];simp only [G,V,Fin.addCases_right,Fin.addCases_left]
      have finiteWeight a : w (Fa a)=1 := by simp only [Fa,w,Fin.addCases_right]
      have finiteVal a : V (Fa a)=y a := by simp only [Fa,V,Fin.addCases_right]
      have hits (z : Fin 2) : ∃ a,J a=T (Fin.natAdd 3 z) := by
        by_cases yes : ∃ a,J a=T (Fin.natAdd 3 z)
        · exact yes
        · have pp := (full rfl _ (fun a eq=>yes ⟨a,eq⟩)).1
          change 0<w (T (Fin.natAdd 3 z)) at pp
          simp only [td,G,w,Fin.addCases_right,Fin.addCases_left] at pp
          grind only
      have split x : w x=0→∃ t : Fin 5,x=T t := by
        refine Fin.addCases (motive:=fun x=>w x=0→∃ t : Fin 5,x=T t) ?_ ?_ x
        · exact fun j _=>⟨Fin.castLE (by decide : 3≤5) j,rfl⟩
        · intro b
          refine Fin.addCases (motive:=fun b=>w (Fin.natAdd 3 b)=0→∃ t : Fin 5,Fin.natAdd 3 b=T t) ?_ ?_ b
          · intro d _
            exact ⟨Fin.natAdd 3 (Fin.cast hb d),Fin.ext rfl⟩
          · intro a h
            have hh : w (Fa a)=0 := h
            rw [finiteWeight] at hh
            grind only
      have zY a : y a=(fun _=>0) := by
        have no j : J j≠Fa a := by
          intro eq
          have h : w (J j)=0 := cz j
          rw [eq,finiteWeight] at h
          grind only
        have z := (full rfl _ no).2
        change V (Fa a)=(fun _=>0) at z
        rwa [finiteVal] at z
      obtain ⟨t,⟨a,ae⟩,no,c',cp',anti⟩ := plane_triangle_all_guards_normalize_general hb V T Ti (fun d=>v (B.D d))
        tV J Ji c cp bal ind (fun a=>split _ (cz a)) hits
      have cw (p : Fin 3) : w (T (Fin.castAdd 2 p))=Fin.cases X.weight (fun a=>(P.cov (I a)).pk.weight) p := by
        rw [show T (Fin.castAdd 2 p)=Fin.castAdd (B.b+f) p from Fin.ext rfl]
        simp only [w,Fin.addCases_left]
      have cv (p : Fin 3) : V (T (Fin.castAdd 2 p))=Fin.cases X.val (fun a=>(P.cov (I a)).pk.val) p := by
        rw [show T (Fin.castAdd 2 p)=Fin.castAdd (B.b+f) p from Fin.ext rfl]
        simp only [V,Fin.addCases_left]
      have wp : Fin.cases X.weight (fun a=>(P.cov (I a)).pk.weight) t=(0:R) := by
        have z : w (T (Fin.castAdd 2 t))=0 := ae ▸ cz a
        rwa [cw] at z
      rw [cv] at anti
      have e (b : Fin 2) (nb : b.succ≠t) :
          0<(P.cov (I b)).pk.weight ∧ (P.cov (I b)).pk.val=(fun _=>0) := by
        have r := full rfl _ (no b.succ nb)
        change 0<w (T (Fin.castAdd 2 b.succ)) ∧ V (T (Fin.castAdd 2 b.succ))=(fun _=>0) at r
        simpa only [cw,cv,Fin.cases_succ] using r
      rcases (by decide : ∀ t : Fin 3,t=0∨t=1∨t=2) t with rfl|rfl|rfl
      · exact Or.inr (Or.inr (Or.inl (B.rank_four_pure_then_head_all_guards_two_retained_full_span
          i j k l ki kj li lj kl hb P K0 sp y yl (by omega) H σ ss X wp c' cp' anti qg
          (e 0 (by decide)).1 (e 0 (by decide)).2 (e 1 (by decide)).1 (e 1 (by decide)).2 zY)))
      · rcases B.rank_four_four_covers_initial_both_guards hq hb ha count k P K0 sp y yl wp c' cp' anti with w4|w3
        · exact Or.inr (Or.inl w4)
        · exact Or.inr (Or.inr (Or.inl w3))
      · rcases B.rank_four_four_covers_initial_both_guards hq hb ha count l P K0 sp y yl wp c' cp' anti with w4|w3
        · exact Or.inr (Or.inl w4)
        · exact Or.inr (Or.inr (Or.inl w3))

end AwgnCompletion
open Lean in
run_cmd do
  let env := (←getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for ax in ←Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains ax do
          throwError m!"unexpected axiom {ax} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
