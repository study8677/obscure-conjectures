import AWGNFourteenthLowOneGuardActiveRoutesSevenResidual
import AWGNSimplexRegularFirstHistoryFive

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent joinVectors)
open AwgnFieldToolkit (le_of_lt)

def FourteenthLowFamilyLabelsSevenResidual.activatesAllSites {m n f h : Nat} {base : List (CentroidBlock m)}
    {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h) (i : Fin B.q) :
    Fin ((B.k i+1)+B.b)→CentroidBlock m := Fin.addCases (B.A i) B.D

def FourteenthLowFamilyLabelsSevenResidual.activatesAllProbes {m n f h : Nat} {base : List (CentroidBlock m)}
    {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h) (i : Fin B.q) :
    Fin (B.k i+B.b)→Fin (n+7)→R :=
      joinVectors (fun j : Fin (B.k i)=>v (B.A i j.succ)) (fun a=>v (B.D a))

structure LowAllGuardsInitialActivationSevenResidual {m n f h : Nat} {base : List (CentroidBlock m)}
    {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h) (i j : Fin B.q)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (y : Fin f→Fin (n+7)→R) where
  stage : ActivatedSimplexGuards P.W Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame
    (B.activatesAllSites i) (B.activatesAllProbes i)
  inj : Function.Injective (B.activatesAllSites i)
  mem : ∀ u,B.activatesAllSites i u∈base
  fdis : ∀ u l,B.F u≠B.activatesAllSites i l
  jdis : ∀ u l,B.A j u≠B.activatesAllSites i l
  pInd : CoordinateIndependent (B.activatesAllProbes i)
  pW : ∀ w l,dot (P.W0 w) (B.activatesAllProbes i l)=0
  pY : ∀ l u,dot (B.activatesAllProbes i l) (y u)=0
  pJ : ∀ l,dot (B.activatesAllProbes i l) (P.cov j).pk.val=0
  pTail : ∀ l b,dot (B.activatesAllProbes i l) (v (B.A j b))=0

set_option maxHeartbeats 23000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.low_all_guards_initial_activation {m n f h : Nat} {base : List (CentroidBlock m)}
    {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h) (i j : Fin B.q) (ij : i≠j)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (iz : (P.cov i).pk.weight=0) (r : Fin B.b→R) (rp : ∀ a,0<r a)
    (anti : (P.cov i).pk.val=(fun j=> -(coordinates (fun a=>v (B.D a)) r j)))
    (K0 : 0≤K) (sp : ∀ t,0<s t) (y : Fin f→Fin (n+7)→R)
    (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j)) :
    Nonempty (LowAllGuardsInitialActivationSevenResidual B i j P y) := by
  classical
  let A := B.A i
  let D := B.D
  let V := fun i=>v (D i)
  let p := fun u=>(P.cov u).pk
  let good := fun D=>D∈base
  let E := B.activatesAllProbes i
  let C := B.activatesAllSites i
  let g := fun t a=>compactSiteWeight (fun _ : Fin 1=>Z t (D a)) 0
  have gL a : RealConverges (fun t=>g t a) 0 := B.dz a ▸ P.iw _ (B.dm a)
  have EI : CoordinateIndependent E := AwgnFieldProjection.independent_orthogonal_join _ _
    (B.tail_independent i) B.dd (fun u a=>B.ed i u.succ a)
  have geo := physical_mixed_frame_limit_geometry P.W P.W0 P.WL Z P.o good s K P.H P.Q P.S P.G P.frame
  have Wnorm U (m : U∈base) a : dot (P.W0 a) (v U)=0 := geo.2.1 _ m _ _
    (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>compact_weight_profile_mass _ _) (P.iv _ m) a
  have EW u l : dot (P.W0 u) (E l)=0 := Fin.addCases (motive:=fun l=>dot (P.W0 u) (E l)=0)
    (fun a=>by simpa only [E,FourteenthLowFamilyLabelsSevenResidual.activatesAllProbes,joinVectors,Fin.addCases_left] using Wnorm _ (B.am i a.succ) u)
    (fun a=>by simpa only [E,FourteenthLowFamilyLabelsSevenResidual.activatesAllProbes,joinVectors,Fin.addCases_right] using Wnorm _ (B.dm a) u) l
  have inj : Function.Injective C := fin_join_injective_disjoint A D (B.ai i) B.di (fun a d=>Ne.symm (B.da d i a))
  have mem l : C l∈base := Fin.addCases (motive:=fun l=>C l∈base)
    (fun a=>by simpa only [C,FourteenthLowFamilyLabelsSevenResidual.activatesAllSites,Fin.addCases_left] using B.am i a)
    (fun a=>by simpa only [C,FourteenthLowFamilyLabelsSevenResidual.activatesAllSites,Fin.addCases_right] using B.dm a) l
  have fdis u l : B.F u≠C l := Fin.addCases (motive:=fun l=>B.F u≠C l)
    (fun a=>by simpa only [C,FourteenthLowFamilyLabelsSevenResidual.activatesAllSites,Fin.addCases_left] using B.fa u i a)
    (fun a=>by simpa only [C,FourteenthLowFamilyLabelsSevenResidual.activatesAllSites,Fin.addCases_right] using Ne.symm (B.df a u)) l
  have jdis u l : B.A j u≠C l := Fin.addCases (motive:=fun l=>B.A j u≠C l)
    (fun a=>by simpa only [C,FourteenthLowFamilyLabelsSevenResidual.activatesAllSites,Fin.addCases_left] using B.dis j i (Ne.symm ij) u a)
    (fun a=>by simpa only [C,FourteenthLowFamilyLabelsSevenResidual.activatesAllSites,Fin.addCases_right] using Ne.symm (B.da a j u)) l
  obtain ⟨RA⟩ := (P.cov i).centered P.WL P.frame (B.am i) iz (B.lp i) (B.lm i) (B.lz i) (fun l=>P.iv _ (B.am i l))
  obtain ⟨St⟩ := physical_simplex_first_regular_activation P.W P.W0 geo.1 P.WL Z P.o good s K P.H P.Q P.S P.G
    P.frame K0 sp A D (B.am i) B.dm inj v (p i) iz RA 0 Fin.succ r rp anti EI EW
    (fun a=>P.iv _ (B.dm a)) gL (fun a=>B.da a i)
  have Q := simplex_family_compact_pair_geometry (fun u=>B.k u+1) P.W P.W0 P.WL Z P.o good
    B.A B.am B.dis B.F B.fm B.fi B.fa s K P.H P.Q P.S P.G P.frame ω v B.az B.l B.lp B.lz
    (fun a : Fin (B.k i)=>⟨i,a.succ⟩) id (fun t=>Nat.lt_succ_self t) p y yl P.iw P.iv
  let U := fun t l=>coordinates (fun a=>Z t (B.A l a)) ((p l).α t)
  let Pr := fun t l=>orthogonalResidual (fun a=>P.W t ((p l).p a)) ((p l).h t) (U t l)
  let w := fun t l=>compactSiteWeight (fun _ : Fin 1=>Pr t l) 0
  have force l (mp : dot (p i).val l≤0) (vp : ∀ a,dot (V a) l≤0) (a : Fin B.b) : dot (V a) l=0 := by
    apply polar_guard_blocks_every_positive_coordinate V r l (p i).val (fun a=>le_of_lt (rp a)) anti vp ?_ a (rp a)
    rwa [dot_comm]
  have guardY u a : dot (V a) (y u)=0 := force _ (
    normalized_relative_pair_score_nonpositive _ (fun t=>Pr t i) (fun t=>Z t (B.F u)) (fun t=>w t i) (fun _=>1)
      K 0 1 (p i).val (y u) (covering_simplex_external_relative (p i) _ (B.fm u) (B.fa u i))
      (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>by grind only) (iz ▸ (p i).weightL) (limit_const 1)
      (by rw [AwgnFieldToolkit.zero_mul]) (p i).valL (fun a=>by simpa only [Lean.Grind.Semiring.one_mul] using yl u a))
    (fun d=>projected_polar_from_diverging_anchor (fun t=>Z t (D d)) (fun t=>Z t (B.F u)) (fun t=>g t d) _ _ K
      (fun _=>le_of_lt (compact_weight_positive _ _)) (gL d) (P.iv _ (B.dm d)) (yl u)
      (fun t=>P.frame.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 t _ _ (B.dm d) (B.fm u) (B.df d u))) a
  have guardJ a : dot (V a) (p j).val=0 := force _ (
    normalized_relative_pair_score_nonpositive _ (fun t=>Pr t i) (fun t=>Pr t j) (fun t=>w t i) (fun t=>w t j)
      K 0 (p j).weight (p i).val (p j).val (covering_simplex_relative_cross (p i) (p j) (B.am j) (B.dis j i (Ne.symm ij)) P.frame.2.1)
      (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>le_of_lt (compact_weight_positive _ _))
      (iz ▸ (p i).weightL) (p j).weightL (by rw [AwgnFieldToolkit.zero_mul]) (p i).valL (p j).valL) (fun d=>by
        rw [dot_comm]
        exact normalized_relative_pair_score_nonpositive _ (fun t=>Pr t j) (fun t=>Z t (D d)) (fun t=>w t j) (fun t=>g t d)
          K (p j).weight 0 (p j).val (V d) (covering_simplex_external_relative (p j) _ (B.dm d) (B.da d j))
          (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>le_of_lt (compact_weight_positive _ _))
          (p j).weightL (gL d) (by rw [AwgnFieldToolkit.mul_zero]) (p j).valL (P.iv _ (B.dm d))) a
  have EY l u : dot (E l) (y u)=0 := Fin.addCases (motive:=fun l=>dot (E l) (y u)=0)
    (fun a=>by simpa only [E,FourteenthLowFamilyLabelsSevenResidual.activatesAllProbes,joinVectors,Fin.addCases_left,Fin.addCases_right]
      using Q.2.1 a (Fin.natAdd B.q u))
    (fun a=>by simpa only [E,FourteenthLowFamilyLabelsSevenResidual.activatesAllProbes,joinVectors,Fin.addCases_right,V] using guardY u a) l
  have EJ l : dot (E l) (p j).val=0 := Fin.addCases (motive:=fun l=>dot (E l) (p j).val=0)
    (fun a=>by simpa only [E,FourteenthLowFamilyLabelsSevenResidual.activatesAllProbes,joinVectors,Fin.addCases_left] using Q.2.1 a (Fin.castAdd f j))
    (fun a=>by simpa only [E,FourteenthLowFamilyLabelsSevenResidual.activatesAllProbes,joinVectors,Fin.addCases_right,V] using guardJ a) l
  have ET l b : dot (E l) (v (B.A j b))=0 := Fin.addCases (motive:=fun l=>dot (E l) (v (B.A j b))=0)
    (fun a=>by simpa only [E,FourteenthLowFamilyLabelsSevenResidual.activatesAllProbes,joinVectors,Fin.addCases_left] using B.ao i j ij a.succ b)
    (fun a=>by simpa only [E,FourteenthLowFamilyLabelsSevenResidual.activatesAllProbes,joinVectors,Fin.addCases_right,dot_comm] using B.ed j b a) l
  exact ⟨⟨St,inj,mem,fdis,jdis,EI,EW,EY,EJ,ET⟩⟩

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
