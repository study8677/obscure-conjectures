import AWGNFourteenthLowOneGuardActiveRoutesSevenResidual
import AWGNSimplexRegularFirstHistoryFive

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent joinVectors)
open AwgnFieldToolkit (le_of_lt)

def FourteenthLowFamilyLabelsSevenResidual.activatesOneSites {m n f h : Nat} {base : List (CentroidBlock m)}
    {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h) (i : Fin B.q) (a : Fin B.b) :
    Fin ((B.k i+1)+1)→CentroidBlock m := Fin.addCases (B.A i) (fun _ : Fin 1=>B.D a)

def FourteenthLowFamilyLabelsSevenResidual.activatesOneProbes {m n f h : Nat} {base : List (CentroidBlock m)}
    {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h) (i : Fin B.q) (a : Fin B.b) :
    Fin (B.k i+1)→Fin (n+7)→R :=
      joinVectors (fun j : Fin (B.k i)=>v (B.A i j.succ)) (fun _ : Fin 1=>v (B.D a))

structure LowOneGuardInitialActivationSevenResidual {m n f h : Nat} {base : List (CentroidBlock m)}
    {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h) (i j : Fin B.q) (a : Fin B.b)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (y : Fin f→Fin (n+7)→R) where
  stage : ActivatedSimplexGuards P.W Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame
    (B.activatesOneSites i a) (B.activatesOneProbes i a)
  inj : Function.Injective (B.activatesOneSites i a)
  mem : ∀ u,B.activatesOneSites i a u∈base
  fdis : ∀ u l,B.F u≠B.activatesOneSites i a l
  jdis : ∀ u l,B.A j u≠B.activatesOneSites i a l
  pInd : CoordinateIndependent (B.activatesOneProbes i a)
  pW : ∀ w l,dot (P.W0 w) (B.activatesOneProbes i a l)=0
  pY : ∀ l u,dot (B.activatesOneProbes i a l) (y u)=0
  pJ : ∀ l,dot (B.activatesOneProbes i a l) (P.cov j).pk.val=0
  pTail : ∀ l b,dot (B.activatesOneProbes i a l) (v (B.A j b))=0

set_option maxHeartbeats 23000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.low_one_guard_initial_activation {m n f h : Nat} {base : List (CentroidBlock m)}
    {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h) (i j : Fin B.q) (ij : i≠j) (d : Fin B.b)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (iz : (P.cov i).pk.weight=0) (r : R) (rp : 0<r)
    (opp : ∀ u,(P.cov i).pk.val u+r*v (B.D d) u=0)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (y : Fin f→Fin (n+7)→R)
    (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j)) :
    Nonempty (LowOneGuardInitialActivationSevenResidual B i j d P y) := by
  classical
  let A := B.A i
  let D := B.D d
  let V : Fin 1→Fin (n+7)→R := fun _=>v D
  let p := fun u=>(P.cov u).pk
  let good := fun D=>D∈base
  let E := B.activatesOneProbes i d
  let C := B.activatesOneSites i d
  let g := fun t=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0
  have gL : RealConverges g 0 := B.dz d ▸ P.iw _ (B.dm d)
  have V0 : ∃ a,v D a≠0 := by
    apply Classical.byContradiction
    intro no
    let c : Fin B.b→R := fun u=>if u=d then 1 else 0
    have Z l : finSum (fun u=>c u*v (B.D u) l)=0 := by
      have H : (fun u=>c u*v (B.D u) l)=(fun _=>0) := by
        funext u;by_cases e : u=d
        · subst u;have e : v D l=0 := Classical.byContradiction (fun h=>no ⟨l,h⟩)
          change c d*v D l=0;rw [e,AwgnFieldToolkit.mul_zero]
        · simp only [c,e,ite_false,AwgnFieldToolkit.zero_mul]
      rw [H,AwgnFieldProjection.finSum_zero]
    have E := B.dd c Z d
    simp only [c,ite_true] at E
    grind only
  have Vp : 0<dot (v D) (v D) := by
    obtain ⟨a,hn⟩ := V0
    have H := AwgnFieldProjection.dot_self_nonneg (v D)
    apply Classical.byContradiction
    intro no
    exact hn (AwgnFieldProjection.dot_self_eq_zero _ (by grind only) a)
  have VI := one_row_independent_of_positive (v D) Vp
  have EI : CoordinateIndependent E := AwgnFieldProjection.independent_orthogonal_join _ _
    (B.tail_independent i) VI (fun u _=>B.ed i u.succ d)
  have geo := physical_mixed_frame_limit_geometry P.W P.W0 P.WL Z P.o good s K P.H P.Q P.S P.G P.frame
  have Wnorm U (m : U∈base) a : dot (P.W0 a) (v U)=0 := geo.2.1 _ m _ _
    (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>compact_weight_profile_mass _ _) (P.iv _ m) a
  have EW u l : dot (P.W0 u) (E l)=0 := Fin.addCases (motive:=fun l=>dot (P.W0 u) (E l)=0)
    (fun a=>by simpa only [E,FourteenthLowFamilyLabelsSevenResidual.activatesOneProbes,joinVectors,Fin.addCases_left] using Wnorm _ (B.am i a.succ) u)
    (fun a=>by simpa only [E,FourteenthLowFamilyLabelsSevenResidual.activatesOneProbes,joinVectors,Fin.addCases_right] using Wnorm _ (B.dm d) u) l
  have inj : Function.Injective C := fin_join_injective_disjoint A (fun _ : Fin 1=>D) (B.ai i)
    (fun _ _ _=>Subsingleton.elim _ _) (fun a _=>Ne.symm (B.da d i a))
  have mem l : C l∈base := Fin.addCases (motive:=fun l=>C l∈base)
    (fun a=>by simpa only [C,FourteenthLowFamilyLabelsSevenResidual.activatesOneSites,Fin.addCases_left] using B.am i a)
    (fun a=>by simpa only [C,FourteenthLowFamilyLabelsSevenResidual.activatesOneSites,Fin.addCases_right] using B.dm d) l
  have fdis u l : B.F u≠C l := Fin.addCases (motive:=fun l=>B.F u≠C l)
    (fun a=>by simpa only [C,FourteenthLowFamilyLabelsSevenResidual.activatesOneSites,Fin.addCases_left] using B.fa u i a)
    (fun a=>by simpa only [C,FourteenthLowFamilyLabelsSevenResidual.activatesOneSites,Fin.addCases_right] using Ne.symm (B.df d u)) l
  have jdis u l : B.A j u≠C l := Fin.addCases (motive:=fun l=>B.A j u≠C l)
    (fun a=>by simpa only [C,FourteenthLowFamilyLabelsSevenResidual.activatesOneSites,Fin.addCases_left] using B.dis j i (Ne.symm ij) u a)
    (fun a=>by simpa only [C,FourteenthLowFamilyLabelsSevenResidual.activatesOneSites,Fin.addCases_right] using Ne.symm (B.da d j u)) l
  have anti : (p i).val=(fun j=> -(coordinates V (fun _=>r) j)) := by
    funext j
    simp only [V,coordinates,AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size,
      AwgnFieldToolkit.add_zero]
    have H := opp j
    grind only
  obtain ⟨RA⟩ := (P.cov i).centered P.WL P.frame (B.am i) iz (B.lp i) (B.lm i) (B.lz i) (fun l=>P.iv _ (B.am i l))
  obtain ⟨St⟩ := physical_simplex_first_regular_activation P.W P.W0 geo.1 P.WL Z P.o good s K P.H P.Q P.S P.G
    P.frame K0 sp A (fun _ : Fin 1=>D) (B.am i) (fun _=>B.dm d) inj v (p i) iz RA 0 Fin.succ
    (fun _=>r) (fun _=>rp) anti EI EW (fun _=>P.iv _ (B.dm d)) (fun _=>gL) (fun _=>B.da d i)
  have Q := simplex_family_compact_pair_geometry (fun u=>B.k u+1) P.W P.W0 P.WL Z P.o good
    B.A B.am B.dis B.F B.fm B.fi B.fa s K P.H P.Q P.S P.G P.frame ω v B.az B.l B.lp B.lz
    (fun a : Fin (B.k i)=>⟨i,a.succ⟩) id (fun t=>Nat.lt_succ_self t) p y yl P.iw P.iv
  let U := fun t l=>coordinates (fun a=>Z t (B.A l a)) ((p l).α t)
  let Pr := fun t l=>orthogonalResidual (fun a=>P.W t ((p l).p a)) ((p l).h t) (U t l)
  let w := fun t l=>compactSiteWeight (fun _ : Fin 1=>Pr t l) 0
  have force (l : Fin (n+7)→R) (ai : dot (p i).val l≤0) (da : dot (v D) l≤0) : dot (v D) l=0 := by
    have E : (p i).val=(fun a=>(-r)*v D a) := by funext a;have H:=opp a;grind only
    rw [E,dot_scale_left_real] at ai
    have L : r*(-dot (v D) l)≤r*0 := by
      rwa [AwgnFieldToolkit.mul_zero,show r*(-dot (v D) l)=(-r)*dot (v D) l from by grind only]
    have H := positive_scale_le_cancel rp L
    grind only
  have guardY u : dot (v D) (y u)=0 := force _ (
    normalized_relative_pair_score_nonpositive _ (fun t=>Pr t i) (fun t=>Z t (B.F u)) (fun t=>w t i) (fun _=>1)
      K 0 1 (p i).val (y u) (covering_simplex_external_relative (p i) _ (B.fm u) (B.fa u i))
      (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>by grind only) (iz ▸ (p i).weightL) (limit_const 1)
      (by rw [AwgnFieldToolkit.zero_mul]) (p i).valL (fun a=>by simpa only [Lean.Grind.Semiring.one_mul] using yl u a))
    (projected_polar_from_diverging_anchor (fun t=>Z t D) (fun t=>Z t (B.F u)) g _ _ K
      (fun _=>le_of_lt (compact_weight_positive _ _)) gL (P.iv _ (B.dm d)) (yl u)
      (fun t=>P.frame.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 t _ _ (B.dm d) (B.fm u) (B.df d u)))
  have guardJ : dot (v D) (p j).val=0 := force _ (
    normalized_relative_pair_score_nonpositive _ (fun t=>Pr t i) (fun t=>Pr t j) (fun t=>w t i) (fun t=>w t j)
      K 0 (p j).weight (p i).val (p j).val (covering_simplex_relative_cross (p i) (p j) (B.am j) (B.dis j i (Ne.symm ij)) P.frame.2.1)
      (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>le_of_lt (compact_weight_positive _ _))
      (iz ▸ (p i).weightL) (p j).weightL (by rw [AwgnFieldToolkit.zero_mul]) (p i).valL (p j).valL) (by
        rw [dot_comm]
        exact normalized_relative_pair_score_nonpositive _ (fun t=>Pr t j) (fun t=>Z t D) (fun t=>w t j) g
          K (p j).weight 0 (p j).val (v D) (covering_simplex_external_relative (p j) D (B.dm d) (B.da d j))
          (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>le_of_lt (compact_weight_positive _ _))
          (p j).weightL gL (by rw [AwgnFieldToolkit.mul_zero]) (p j).valL (P.iv _ (B.dm d)))
  have EY l u : dot (E l) (y u)=0 := Fin.addCases (motive:=fun l=>dot (E l) (y u)=0)
    (fun a=>by simpa only [E,FourteenthLowFamilyLabelsSevenResidual.activatesOneProbes,joinVectors,Fin.addCases_left,Fin.addCases_right]
      using Q.2.1 a (Fin.natAdd B.q u))
    (fun a=>by simpa only [E,FourteenthLowFamilyLabelsSevenResidual.activatesOneProbes,joinVectors,Fin.addCases_right] using guardY u) l
  have EJ l : dot (E l) (p j).val=0 := Fin.addCases (motive:=fun l=>dot (E l) (p j).val=0)
    (fun a=>by simpa only [E,FourteenthLowFamilyLabelsSevenResidual.activatesOneProbes,joinVectors,Fin.addCases_left] using Q.2.1 a (Fin.castAdd f j))
    (fun a=>by simpa only [E,FourteenthLowFamilyLabelsSevenResidual.activatesOneProbes,joinVectors,Fin.addCases_right] using guardJ) l
  have ET l b : dot (E l) (v (B.A j b))=0 := Fin.addCases (motive:=fun l=>dot (E l) (v (B.A j b))=0)
    (fun a=>by simpa only [E,FourteenthLowFamilyLabelsSevenResidual.activatesOneProbes,joinVectors,Fin.addCases_left] using B.ao i j ij a.succ b)
    (fun a=>by simpa only [E,FourteenthLowFamilyLabelsSevenResidual.activatesOneProbes,joinVectors,Fin.addCases_right,dot_comm] using B.ed j b d) l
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
