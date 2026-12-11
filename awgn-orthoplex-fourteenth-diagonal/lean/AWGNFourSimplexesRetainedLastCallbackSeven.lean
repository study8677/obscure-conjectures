import AWGNOmitFamilyIndex
import AWGNRetainedSimplexLastActivationWithDisjointSponsorsSeven
import AWGNHistoricalGuardSponsor
import AWGNTwoPolarActiveLabels
import AWGNCenteredSimplexRatesRebase

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 16000000 in
theorem four_simplexes_retained_last_callback_seven {m n a orig f : Nat} (b : Fin 3→Nat)
    (W : Nat→Fin n→Fin (n+7)→R) (W0 : Fin n→Fin (n+7)→R) (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (Z : Nat→CentroidBlock m→Fin (n+7)→R) (o : Fin n→CentroidBlock m) (good : CentroidBlock m→Prop)
    (s : Nat→R) (K H Q S G : R) (K0 : 0≤K) (sp : ∀ t,0<s t) (fr : PhysicalMixedFrameTail Z W o good s K H Q S G)
    (A : Fin (a+1)→CentroidBlock m) (ag : ∀ i,good (A i)) (ai : Function.Injective A)
    (α : Nat→Fin (a+1)→R) (ap : ∀ t i,0<α t i) (am : ∀ t,finSum (α t)=1)
    (rate : ∀ i j,RealConverges (fun t=>s t*s t*zeroSelfDeficit (fun l=>Z t (A l)) K i j*α t j/α t i) 0)
    (head : PreparedBlockCrossBudget W Z o good s K S A α)
    (headI : Function.Injective head.p)
    (a0 : ∀ j,RealConverges (fun t=>orthogonalResidual (fun k=>W t (head.p k)) (head.hp t)
      (coordinates (fun k=>Z t (A k)) (α t)) j) 0)
    (B : (i : Fin 3)→Fin (b i+1)→CentroidBlock m) (bg : ∀ i j,good (B i j)) (bi : ∀ i,Function.Injective (B i))
    (bc : ∀ i j l,B i j≠A l) (bb : ∀ i j,i≠j→∀ u w,B i u≠B j w)
    (v : CentroidBlock m→Fin (n+7)→R) (ω : CentroidBlock m→R) (bz : ∀ i j,ω (B i j)=0)
    (pb : ∀ i,SimplexCompactCovering W W0 Z o good (B i) s K S v id)
    (l : (i : Fin 3)→Fin (b i+1)→R) (lp : ∀ i j,0<l i j)
    (lz : ∀ i,coordinates (fun j=>v (B i j)) (l i)=(fun _=>0))
    (F : Fin f→CentroidBlock m) (fg : ∀ i,good (F i)) (fi : Function.Injective F)
    (fc : ∀ i j,F i≠A j) (fb : ∀ i j k,F i≠B j k)
    (f0 : ∀ i j,RealConverges (fun t=>Z t (F i) j) 0)
    (D : CentroidBlock m) (dg : good D) (dz : ω D=0)
    (dc : ∀ i,D≠A i) (db : ∀ i j,D≠B i j) (df : ∀ i,D≠F i)
    (dp : 0<dot (v D) (v D))
    (sel : Fin 3) (dep : CoordinateIndependent (fun j : Fin (b sel)=>v (B sel j.succ)))
    (ort : ∀ j : Fin (b sel),dot (v (B sel j.succ)) (v D)=0)
    (sz : (pb sel).weight=0) (br : CenteredSimplexPhysicalRates W W0 Z o good (B sel) s K H Q S G fr v (pb sel))
    (β : R) (βp : 0<β) (rep : (pb sel).val=(fun u=> -(β*v D u)))
    (other0 : ∀ i,i≠sel→∀ j,RealConverges (fun t=>orthogonalResidual (fun k=>W t ((pb i).p k))
      ((pb i).h t) (coordinates (fun k=>Z t (B i k)) ((pb i).α t)) j) 0)
    (A0 : Fin (orig+1)→CentroidBlock m) (a0g : ∀ i,good (A0 i)) (a0z : ∀ i,ω (A0 i)=0)
    (a0d : ∀ i,A0 i≠D) (a0b : ∀ i j,A0 i≠B sel j)
    (lA : Fin (orig+1)→R) (lAp : ∀ i,0<lA i) (lAz : coordinates (fun i=>v (A0 i)) lA=(fun _=>0))
    (DS : Fin 2→CentroidBlock m) (DSg : ∀ i,good (DS i)) (DSz : ∀ i,ω (DS i)=0)
    (DSd : ∀ i,DS i≠D) (DSb : ∀ i j,DS i≠B sel j)
    (hist : ∀ i,HistoricalGuardSponsor W Z o good s K S (v (DS i)))
    (hsD : ∀ i j,(hist i).atoms j≠D) (hsB : ∀ i j k,(hist i).atoms j≠B sel k)
    (span : ∀ x : Fin (n+7)→R,(∀ i,dot (W0 i) x=0)→(∀ j,dot (v (A0 j)) x=0)→
      (∀ i j,dot (v (B i j)) x=0)→dot (v D) x=0→(∀ i,dot (v (DS i)) x=0)→x=(fun _=>0)) :
    let inv := fun t D=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0
    (∀ D,good D→RealConverges (fun t=>inv t D) (ω D)) →
    (∀ D,good D→∀ j,RealConverges (fun t=>inv t D*Z t D j) (v D j)) →
    Nonempty (StableGroupTargetWitness 4 good Z F) := by
  intro inv iw iv
  let k := omitFamilyIndex sel
  have ki : Function.Injective k := omitFamilyIndex_inj sel
  have kj i : k i≠sel := omitFamilyIndex_not sel i
  let ar : Fin 3→Nat := Fin.cases orig (fun u=>b (k u))
  let core : (i : Fin 3)→Fin (ar i+1)→CentroidBlock m :=
    Fin.cases (motive:=fun i=>Fin (ar i+1)→CentroidBlock m) A0 (fun u=>B (k u))
  let lc : (i : Fin 3)→Fin (ar i+1)→R :=
    Fin.cases (motive:=fun i=>Fin (ar i+1)→R) lA (fun u=>l (k u))
  have span' (x : Fin (n+7)→R) (xw : ∀ i,dot (W0 i) x=0)
      (xs : ∀ j : Fin (b sel),dot (v (B sel j.succ)) x=0)
      (xd : ∀ _ : Fin 1,dot (v D) x=0) (xc : ∀ i j,dot (v (core i j)) x=0)
      (xe : ∀ i,dot (v (DS i)) x=0) : x=(fun _=>0) := by
    apply span x xw (fun j=>xc 0 j) _ (xd 0) xe
    intro i j
    rcases omitFamilyIndex_covers sel i with eq|⟨j',eq⟩
    · subst i
      refine Fin.cases ?_ xs j
      have H := congrArg (dot x) (lz sel)
      rw [AwgnFieldProjection.dot_coordinates,AwgnFieldProjection.dot_zero_right,AwgnFieldProjection.finSum_succ] at H
      have S : (fun i : Fin (b sel)=>l sel i.succ*dot x (v (B sel i.succ)))=(fun _=>0) := by
        funext i;rw [dot_comm x,xs,AwgnFieldToolkit.mul_zero]
      rw [S,AwgnFieldProjection.finSum_zero,AwgnFieldToolkit.add_zero] at H
      have P := AwgnFieldToolkit.div_mul_cancel (a:=(1:R)) (show l sel 0≠0 by have H:=lp sel 0;grind only)
      have Q := congrArg (fun a:R=>a*(1/l sel 0)) H
      rw [dot_comm]
      grind only
    · revert j
      rw [eq]
      exact xc j'.succ
  have an : (pb sel).val=(fun j=> -(coordinates (fun _ : Fin 1=>v D) (fun _=>β) j)) := by
    rw [rep];funext j
    simp only [coordinates,AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero]
  exact retained_simplex_last_activation_with_disjoint_sponsors_multi_seven ar W W0 WL Z o good s K H Q S G K0 sp fr
    A ag ai α ap am rate head.p head.loc headI head.po head.hp a0
    (B sel) (bg sel) (bi sel) (bc sel) (fun _ : Fin 1=>D) (fun _=>dg)
    (fun (i j : Fin 1) _=>Subsingleton.elim i j) (fun _=>db sel) (fun _=>dc)
    v ω (fun _=>dz) (one_row_independent_of_positive _ dp) (fun i _=>ort i) dep
    (pb sel) sz br (fun _=>β) (fun _=>βp) an
    (fun u=>b (k u)) (fun u=>B (k u)) (fun u=>bg (k u)) (fun u=>bc (k u))
    (fun u=>bb (k u) sel (kj u)) (fun u i _=>Ne.symm (db (k u) i))
    (fun u w ne=>bb _ _ (fun h=>ne (ki h))) (fun u=>pb (k u)) (fun u=>other0 (k u) (kj u))
    F fg fi fc (fun i=>fb i sel) (fun i _=>Ne.symm (df i)) (fun i u=>fb i (k u)) f0
    core (fun i=>Fin.cases (motive:=fun i=>∀ u,good (core i u)) a0g (fun u=>bg (k u)) i)
    (fun i=>Fin.cases (motive:=fun i=>∀ u w,core i u≠B sel w) a0b (fun u=>bb (k u) sel (kj u)) i)
    (fun i=>Fin.cases (motive:=fun i=>∀ u (_ : Fin 1),core i u≠D) (fun i _=>a0d i) (fun u i _=>Ne.symm (db (k u) i)) i)
    (fun i=>Fin.cases (motive:=fun i=>∀ u,ω (core i u)=0) a0z (fun u=>bz (k u)) i)
    lc (fun i=>Fin.cases (motive:=fun i=>∀ u,0<lc i u) lAp (fun u=>lp (k u)) i)
    (fun i=>Fin.cases (motive:=fun i=>coordinates (fun u=>v (core i u)) (lc i)=(fun _=>0)) lAz (fun u=>lz (k u)) i)
    DS DSg DSz DSb (fun i _=>DSd i)
    (fun i=>(hist i).arity) (fun i=>(hist i).atoms) (fun i=>(hist i).goodAtoms) hsB (fun i j _=>hsD i j)
    (fun t i=>(hist i).coeff t) (fun t i=>(hist i).coeffNonneg t) (fun t i=>(hist i).mass t)
    (fun i=>(hist i).budget) (fun i=>(hist i).radius) (fun i=>(hist i).radiusPos) (fun t i=>(hist i).scale t)
    (fun t i=>(hist i).scaleNonneg t) (fun i=>(hist i).vanishes) (fun i=>(hist i).rayLimit)
    span' iw iv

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
