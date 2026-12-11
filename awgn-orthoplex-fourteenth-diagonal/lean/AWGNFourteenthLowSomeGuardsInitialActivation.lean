import AWGNFourteenthLowAllGuardsInitialActivationSevenResidual
import AWGNPhysicalPairSingletonOwnerUnion

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent joinVectors)
open AwgnFieldToolkit (le_of_lt)


def FourteenthLowFamilyLabelsSevenResidual.activatesSomeSites {m n f h c : Nat} {base : List (CentroidBlock m)}
    {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h) (i : Fin B.q) (d : Fin c→Fin B.b) :
    Fin ((B.k i+1)+c)→CentroidBlock m := Fin.addCases (B.A i) (fun k=>B.D (d k))

def FourteenthLowFamilyLabelsSevenResidual.activatesSomeProbes {m n f h c : Nat} {base : List (CentroidBlock m)}
    {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h) (i : Fin B.q) (d : Fin c→Fin B.b) :
    Fin (B.k i+c)→Fin (n+7)→R :=
      joinVectors (fun j : Fin (B.k i)=>v (B.A i j.succ)) (fun a=>v (B.D (d a)))

structure LowSomeGuardsInitialActivationSevenResidual {m n f h c : Nat} {base : List (CentroidBlock m)}
    {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h) (i j : Fin B.q) (d : Fin c→Fin B.b)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (y : Fin f→Fin (n+7)→R) where
  stage : ActivatedSimplexGuards P.W Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame
    (B.activatesSomeSites i d) (B.activatesSomeProbes i d)
  inj : Function.Injective (B.activatesSomeSites i d)
  mem : ∀ u,B.activatesSomeSites i d u∈base
  fdis : ∀ u l,B.F u≠B.activatesSomeSites i d l
  jdis : ∀ u l,B.A j u≠B.activatesSomeSites i d l
  pInd : CoordinateIndependent (B.activatesSomeProbes i d)
  pW : ∀ w l,dot (P.W0 w) (B.activatesSomeProbes i d l)=0
  pY : ∀ l u,dot (B.activatesSomeProbes i d l) (y u)=0
  pJ : ∀ l,dot (B.activatesSomeProbes i d l) (P.cov j).pk.val=0
  pTail : ∀ l b,dot (B.activatesSomeProbes i d l) (v (B.A j b))=0
  ddis : ∀ k,(∀ l,d l≠k)→∀ a,B.D k≠B.activatesSomeSites i d a
  pD : ∀ k,(∀ l,d l≠k)→∀ a,(∀ l,dot (v (B.D (d l))) (v (B.D k))=0) →
    dot (B.activatesSomeProbes i d a) (v (B.D k))=0

set_option maxHeartbeats 23000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.low_some_guards_initial_activation {m n f h c : Nat} {base : List (CentroidBlock m)}
    {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h) (i j : Fin B.q) (ij : i≠j)
    (d : Fin c→Fin B.b) (di : Function.Injective d)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (iz : (P.cov i).pk.weight=0) (r : Fin c→R) (rp : ∀ a,0<r a)
    (anti : (P.cov i).pk.val=(fun j=> -(coordinates (fun a=>v (B.D (d a))) r j)))
    (guardJ : ∀ a,dot (v (B.D (d a))) (P.cov j).pk.val=0)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (y : Fin f→Fin (n+7)→R)
    (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j)) :
    (∀ a u,dot (v (B.D (d a))) (y u)=0) →
    Nonempty (LowSomeGuardsInitialActivationSevenResidual B i j d P y) := by
  intro guardY
  classical
  let A := B.A i
  let D := fun a=>B.D (d a)
  let V := fun i=>v (D i)
  let p := fun u=>(P.cov u).pk
  let good := fun D=>D∈base
  let E := B.activatesSomeProbes i d
  let C := B.activatesSomeSites i d
  let g := fun t a=>compactSiteWeight (fun _ : Fin 1=>Z t (D a)) 0
  have gL a : RealConverges (fun t=>g t a) 0 := B.dz (d a) ▸ P.iw _ (B.dm (d a))
  have EI : CoordinateIndependent E := AwgnFieldProjection.independent_orthogonal_join _ _
    (B.tail_independent i) (independent_injective_owner_subframe _ B.dd d (fun _ _ h=>di h))
    (fun u a=>B.ed i u.succ (d a))
  have geo := physical_mixed_frame_limit_geometry P.W P.W0 P.WL Z P.o good s K P.H P.Q P.S P.G P.frame
  have Wnorm U (m : U∈base) a : dot (P.W0 a) (v U)=0 := geo.2.1 _ m _ _
    (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>compact_weight_profile_mass _ _) (P.iv _ m) a
  have EW u l : dot (P.W0 u) (E l)=0 := Fin.addCases (motive:=fun l=>dot (P.W0 u) (E l)=0)
    (fun a=>by simpa only [E,FourteenthLowFamilyLabelsSevenResidual.activatesSomeProbes,joinVectors,Fin.addCases_left] using Wnorm _ (B.am i a.succ) u)
    (fun a=>by simpa only [E,FourteenthLowFamilyLabelsSevenResidual.activatesSomeProbes,joinVectors,Fin.addCases_right] using Wnorm _ (B.dm (d a)) u) l
  have inj : Function.Injective C := fin_join_injective_disjoint A D (B.ai i) (fun _ _ h=>di (B.di h)) (fun a g=>Ne.symm (B.da (d g) i a))
  have mem l : C l∈base := Fin.addCases (motive:=fun l=>C l∈base)
    (fun a=>by simpa only [C,FourteenthLowFamilyLabelsSevenResidual.activatesSomeSites,Fin.addCases_left] using B.am i a)
    (fun a=>by simpa only [C,FourteenthLowFamilyLabelsSevenResidual.activatesSomeSites,Fin.addCases_right] using B.dm (d a)) l
  have fdis u l : B.F u≠C l := Fin.addCases (motive:=fun l=>B.F u≠C l)
    (fun a=>by simpa only [C,FourteenthLowFamilyLabelsSevenResidual.activatesSomeSites,Fin.addCases_left] using B.fa u i a)
    (fun a=>by simpa only [C,FourteenthLowFamilyLabelsSevenResidual.activatesSomeSites,Fin.addCases_right] using Ne.symm (B.df (d a) u)) l
  have jdis u l : B.A j u≠C l := Fin.addCases (motive:=fun l=>B.A j u≠C l)
    (fun a=>by simpa only [C,FourteenthLowFamilyLabelsSevenResidual.activatesSomeSites,Fin.addCases_left] using B.dis j i (Ne.symm ij) u a)
    (fun a=>by simpa only [C,FourteenthLowFamilyLabelsSevenResidual.activatesSomeSites,Fin.addCases_right] using Ne.symm (B.da (d a) j u)) l
  obtain ⟨RA⟩ := (P.cov i).centered P.WL P.frame (B.am i) iz (B.lp i) (B.lm i) (B.lz i) (fun l=>P.iv _ (B.am i l))
  obtain ⟨St⟩ := physical_simplex_first_regular_activation P.W P.W0 geo.1 P.WL Z P.o good s K P.H P.Q P.S P.G
    P.frame K0 sp A D (B.am i) (fun a=>B.dm (d a)) inj v (p i) iz RA 0 Fin.succ r rp anti EI EW
    (fun a=>P.iv _ (B.dm (d a))) gL (fun a=>B.da (d a) i)
  have Q := simplex_family_compact_pair_geometry (fun u=>B.k u+1) P.W P.W0 P.WL Z P.o good
    B.A B.am B.dis B.F B.fm B.fi B.fa s K P.H P.Q P.S P.G P.frame ω v B.az B.l B.lp B.lz
    (fun a : Fin (B.k i)=>⟨i,a.succ⟩) id (fun t=>Nat.lt_succ_self t) p y yl P.iw P.iv
  have EY l u : dot (E l) (y u)=0 := Fin.addCases (motive:=fun l=>dot (E l) (y u)=0)
    (fun a=>by simpa only [E,FourteenthLowFamilyLabelsSevenResidual.activatesSomeProbes,joinVectors,Fin.addCases_left,Fin.addCases_right]
      using Q.2.1 a (Fin.natAdd B.q u))
    (fun a=>by simpa only [E,FourteenthLowFamilyLabelsSevenResidual.activatesSomeProbes,joinVectors,Fin.addCases_right,V] using guardY a u) l
  have EJ l : dot (E l) (p j).val=0 := Fin.addCases (motive:=fun l=>dot (E l) (p j).val=0)
    (fun a=>by simpa only [E,FourteenthLowFamilyLabelsSevenResidual.activatesSomeProbes,joinVectors,Fin.addCases_left] using Q.2.1 a (Fin.castAdd f j))
    (fun a=>by simpa only [E,FourteenthLowFamilyLabelsSevenResidual.activatesSomeProbes,joinVectors,Fin.addCases_right,V] using guardJ a) l
  have ET l b : dot (E l) (v (B.A j b))=0 := Fin.addCases (motive:=fun l=>dot (E l) (v (B.A j b))=0)
    (fun a=>by simpa only [E,FourteenthLowFamilyLabelsSevenResidual.activatesSomeProbes,joinVectors,Fin.addCases_left] using B.ao i j ij a.succ b)
    (fun a=>by simpa only [E,FourteenthLowFamilyLabelsSevenResidual.activatesSomeProbes,joinVectors,Fin.addCases_right,dot_comm] using B.ed j b (d a)) l
  have ddis k (out : ∀ l,d l≠k) a : B.D k≠C a := Fin.addCases (motive:=fun a=>B.D k≠C a)
    (fun a=>by simpa only [C,FourteenthLowFamilyLabelsSevenResidual.activatesSomeSites,Fin.addCases_left] using B.da k i a)
    (fun a=>by
      simp only [C,FourteenthLowFamilyLabelsSevenResidual.activatesSomeSites,Fin.addCases_right]
      exact fun h=>out a (B.di h.symm)) a
  have pD k (_out : ∀ l,d l≠k) a (cross : ∀ l,dot (v (B.D (d l))) (v (B.D k))=0) : dot (E a) (v (B.D k))=0 := Fin.addCases (motive:=fun a=>dot (E a) (v (B.D k))=0)
    (fun a=>by simpa only [E,FourteenthLowFamilyLabelsSevenResidual.activatesSomeProbes,joinVectors,Fin.addCases_left] using B.ed i a.succ k)
    (fun a=>by simpa only [E,FourteenthLowFamilyLabelsSevenResidual.activatesSomeProbes,joinVectors,Fin.addCases_right] using cross a) a
  exact ⟨⟨St,inj,mem,fdis,jdis,EI,EW,EY,EJ,ET,ddis,pD⟩⟩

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
