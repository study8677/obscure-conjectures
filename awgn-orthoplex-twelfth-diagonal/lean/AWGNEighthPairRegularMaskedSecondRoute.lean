import AWGNPairRegularSupportOwnerMaps
import AWGNInactiveRegularMovingHeadRoute
import AWGNCoveringOwnerFullNormalLimits

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent joinVectors)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 12000000 in
theorem eighth_pair_regular_masked_second_route {m n r b k : Nat}
    (sizes : r+b=3)
    (W : Nat→Fin n→Fin (n+4)→R) (W0 : Fin n→Fin (n+4)→R)
    (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j)) (WI : CoordinateIndependent W0)
    (E : Fin (r+1)→Fin (n+4)→R) (EI : CoordinateIndependent E)
    (EW : ∀ i j,dot (W0 i) (E j)=0)
    (Z : Nat→CentroidBlock m→Fin (n+4)→R) (o : Fin n→CentroidBlock m) (good : CentroidBlock m→Prop)
    (A : Fin 2→CentroidBlock m) (B : Fin 3→CentroidBlock m) (F : Fin (k+1)→CentroidBlock m)
    (ag : ∀ i,good (A i)) (bg : ∀ i,good (B i)) (fg : ∀ i,good (F i))
    (inj : Function.Injective (pairRegularSites A B))
    (fa : ∀ i j,F i≠A j) (fb : ∀ i j,F i≠B j)
    (S : Fin r→Fin 3) (T : Fin b→Fin 3) (Si : Function.Injective S) (Ti : Function.Injective T)
    (part : ∀ i,(∃ j,i=S j) ∨ ∃ j,i=T j) (dis : ∀ i j,S i≠T j)
    (s eps g : Nat→R) (K H Q S0 G : R) (fr : PhysicalMixedFrameTail Z W o good s K H Q S0 G)
    (sp : ∀ t,0<s t) (sL : RealConverges s 0) (ep : ∀ t,0≤eps t) (eL : RealConverges eps 0)
    (gp : ∀ t,0<g t) (α : Nat→Fin 2→R) (β βhat : Nat→Fin 3→R)
    (βZ : ∀ t i,(∀ j,S j≠i)→β t i=0) (βE : ∀ t i,βhat t (S i)=β t (S i))
    (v : Fin 3→Fin (n+4)→R) (VI : CoordinateIndependent v)
    (vn : ∀ i j,dot (W0 i) (v j)=0) (ve : ∀ i j,dot (E i) (v (T j))=0)
    (vv : ∀ i j,i≠j→dot (v i) (v j)≤0)
    (f : Fin (k+1)→Fin (n+4)→R) (fl : ∀ i j,RealConverges (fun t=>Z t (F i) j) (f i j))
    (fn : ∀ i j,dot (W0 i) (f j)=0) (fe : ∀ i j,dot (E i) (f j)=0)
    (C : R) (C0 : 0≤C) (covers : ∀ t i,(∀ j,o i≠pairRegularSites A B j)→centroidRawProfile (Z t (o i))≤C) :
    let hw := fr.2.2.2.2.2.2.2.1
    let src := pairRegularSites A B
    let raw := fun t=>pairRegularSites (α t) (β t)
    let N := fun t=>finSum (raw t)
    let η := fun t i=>raw t i/N t
    let θ := fun t i=>pairRegularSites (α t) (βhat t) i/N t
    let U := fun t=>coordinates (fun j=>Z t (src j)) (η t)
    let P := fun t=>orthogonalResidual (W t) (hw t) (U t)
    let z := fun t i=>compactSiteWeight (fun _ : Fin 1=>Z t (B i)) 0
    (∀ t i,0≤η t i) → (∀ t,finSum (η t)=1) →
    (∀ t i,dot (E i) (P t)=0) → (∀ j,RealConverges (fun t=>g t*P t j) 0) →
    (∀ i,RealConverges (fun t=>z t i) 0) →
    (∀ i j,RealConverges (fun t=>z t i*Z t (B i) j) (v i j)) →
    (∀ t i,realAbs (projectionCoefficients (W t) (hw t) (U t) i)≤
      eps t*mixedOwnerRadius (fun i=>virtualOwnerTag src (o i)) s θ t i) →
    ∃ σ : Nat→Nat,StrictSteps σ ∧
      (HasTargetDotEdges (k+2) (fun t=>Fin.cases (motive:=fun _ : Fin (k+2)=>Fin (n+4)→R) (U (σ t)) (fun i=>Z (σ t) (F i))) ∨
      ∃ q : Nat→R,∃ y : Fin (n+4)→R,∃ c : Fin b→R,
        (∀ t,0<q t) ∧ RealConverges q 0 ∧ (∀ i,0≤c i) ∧ 0<dot y y ∧
        y=(fun j=> -(coordinates (fun i=>v (T i)) c j)) ∧
        (∀ i j,c i=0→0<c j→dot (v (T i)) (v (T j))=0) ∧
        (∀ i,0<c i→∀ j,dot (v (T i)) (f j)=0) ∧
        (∀ j,RealConverges (fun t=>q t*P (σ t) j) (y j)) ∧
        RealConverges (fun t=>g (σ t)/q t) 0 ∧
        ∀ i,RealConverges (fun t=>q t*z (σ t) (T i)*(K-dot (U (σ t)) (Z (σ t) (B (T i))))) (-(dot y (v (T i))))) := by
  intro hw src raw N η θ U P z η0 η1 ort gone zL vL coeff
  let L := fun i=>src (pairSupportIn S i)
  let M := fun i=>B (T i)
  let η' := fun t i=>η t (pairSupportIn S i)
  let U' := fun t=>coordinates (fun j=>Z t (L j)) (η' t)
  let P' := fun t=>orthogonalResidual (W t) (hw t) (U' t)
  have mEq i : src (pairRegularB (T i))=M i := pairRegular_B A B (T i)
  obtain ⟨EU,Em,coefA,coefF⟩ := pair_regular_support_owner_restriction
    W hw Z o A B inj S T Si part dis s eps α β βhat βZ βE coeff
  change ∀ t,U t=U' t at EU
  have EP t : P t=P' t := congrArg (orthogonalResidual (W t) (hw t)) (EU t)
  let Head := joinVectors W0 E
  let HT := fun t=>joinVectors (W t) E
  have HL i j : RealConverges (fun t=>HT t i j) (Head i j) := by
    refine Fin.addCases (motive:=fun i=>RealConverges (fun t=>HT t i j) (Head i j)) ?_ ?_ i
    · intro i;simpa only [HT,Head,joinVectors,Fin.addCases_left] using WL i j
    · intro i;simpa only [HT,Head,joinVectors,Fin.addCases_right] using limit_const (E i j)
  have gen i x (p : ∀ j,dot (W0 j) x=0) (q : ∀ j,dot (E j) x=0) :
      dot (Head i) x=0 := by
    refine Fin.addCases (motive:=fun i=>dot (Head i) x=0) ?_ ?_ i
    · intro i;simpa only [Head,joinVectors,Fin.addCases_left] using p i
    · intro i;simpa only [Head,joinVectors,Fin.addCases_right] using q i
  have Hi : CoordinateIndependent Head := AwgnFieldProjection.independent_orthogonal_join W0 E WI EI EW
  have Hp t i : dot (HT t i) (P' t)=0 := by
    refine Fin.addCases (motive:=fun i=>dot (HT t i) (P' t)=0) ?_ ?_ i
    · intro i
      simpa only [HT,joinVectors,Fin.addCases_left] using orthogonal_residual_spec (W t) (hw t) (U' t) i
    · intro i;simpa only [HT,joinVectors,Fin.addCases_right,←EP t] using ort t i
  have Lgood i : good (L i) := by
    refine Fin.addCases (motive:=fun i=>good (L i)) ?_ ?_ i
    · intro i;change good (L (pairRegularA i));simpa only [L,src,pair_support_in_left,pairRegular_A] using ag i
    · intro i;change good (L (pairRegularB i));simpa only [L,src,pair_support_in_right,pairRegular_B] using bg (S i)
  have Ldis i j : L i≠M j := by
    intro bad
    exact pair_support_in_disjoint S T dis i j (inj (bad.trans (mEq j).symm))
  have LF i j : F i≠L j := by
    refine Fin.addCases (motive:=fun j=>F i≠L j) ?_ ?_ j
    · intro j;change F i≠L (pairRegularA j);simpa only [L,src,pair_support_in_left,pairRegular_A] using fa i j
    · intro j;change F i≠L (pairRegularB j);simpa only [L,src,pair_support_in_right,pairRegular_B] using fb i (S j)
  have cover t i (aa : ∀ j,o i≠L j) (bb : ∀ j,o i≠M j) :
      centroidRawProfile (Z t (o i))≤C := by
    apply covers t i
    intro j
    rcases pair_support_in_partition S T part j with ⟨l,rfl⟩|⟨l,rfl⟩
    · exact aa l
    · change o i≠src (pairRegularB (T l))
      rw [mEq];exact bb l
  have vl i : ∀ j,RealConverges
      (fun t=>z t (T i)*orthogonalResidual (W t) (hw t) (Z t (M i)) j) (v (T i) j) :=
    raw_normal_compact_limit_preserved W W0 hw WI WL (fun t=>Z t (M i)) (fun t=>z t (T i)) (v (T i))
      (fun j=>vn j (T i)) (vL (T i))
  have J := physical_inactive_regular_moving_head_compact_route
    (h:=n+(r+1)) (d:=n+4) (by omega) W W0 WL Head Hi HT HL
    Z o good L M F Lgood (fun i=>bg (T i)) fg Ldis LF (fun i j=>fb i (T j))
    s eps g K H Q S0 G fr sp sL ep eL gp η' (fun t i=>η0 _ _) (fun t=>(Em t).trans (η1 t))
    (fun i=>v (T i)) (independent_injective_owner_subframe v VI T Ti)
    (fun i j=>gen i _ (fun l=>vn l (T j)) (fun l=>ve l j)) (fun i j ne=>vv _ _ (fun h=>ne (Ti h)))
    f fl (fun i j=>gen i _ (fun l=>fn l j) (fun l=>fe l j)) C C0 cover
    Hp (fun j=>by change RealConverges (fun t=>g t*P' t j) 0;simpa only [←EP] using gone j) (fun i=>zL (T i)) (fun i=>vL (T i)) vl coefA coefF
  obtain ⟨σ,ss,h⟩ := J
  refine ⟨σ,ss,?_⟩
  rcases h with h|⟨q,y,c,qp,qL,c0,yp,anti,ort',rec,pL,gL,gap⟩
  · left
    have FF : (fun t=>Fin.cases (motive:=fun _ : Fin (k+2)=>Fin (n+4)→R) (U (σ t)) (fun i=>Z (σ t) (F i))) =
        (fun t=>Fin.cases (motive:=fun _ : Fin (k+2)=>Fin (n+4)→R) (U' (σ t)) (fun i=>Z (σ t) (F i))) := by funext t;rw [EU]
    rw [FF]
    exact h
  · right
    refine ⟨q,y,c,qp,qL,c0,yp,anti,ort',rec,?_,gL,?_⟩
    · intro j
      rw [show (fun t=>q t*P (σ t) j)=(fun t=>q t*P' (σ t) j) by funext t;rw [EP]]
      exact pL j
    · intro i
      rw [show (fun t=>q t*z (σ t) (T i)*(K-dot (U (σ t)) (Z (σ t) (B (T i)))))=
        (fun t=>q t*z (σ t) (T i)*(K-dot (U' (σ t)) (Z (σ t) (B (T i))))) by funext t;rw [EU]]
      exact gap i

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
