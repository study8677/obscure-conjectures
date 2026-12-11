import AWGNPhysicalLabelledVirtualProxy
import AWGNEighthPairSingletonActiveMask
import AWGNProxyFiniteFreeRowLimit

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt mul_nonneg le_trans mul_le_mul_of_nonneg_right)

set_option maxHeartbeats 6000000 in
theorem eighth_pair_singleton_physical_cross_after_balance {m n d : Nat}
    (W : Nat→Fin n→Fin d→R) (Z : Nat→CentroidBlock m→Fin d→R)
    (o : Fin n→CentroidBlock m) (good : CentroidBlock m→Prop) (s : Nat→R)
    (K H Q S G : R) (K0 : 0≤K) (fr : PhysicalMixedFrameTail Z W o good s K H Q S G)
    (A B : Fin 2→CentroidBlock m) (D : CentroidBlock m)
    (α β Θ : Nat→Fin 2→R) (w u lam mu massA eta c : Nat→R)
    (L M C : R) (p q : Fin d→R)
    (PA QB : Nat→Fin d→R)
    (base : ExteriorPairCoveringProjectedPacket W Z o good A α s w K L p PA)
    (recv : ExteriorPairCoveringProjectedPacket W Z o good B β s u K M q QB)
    (sp : ∀ t,0<s t) (sL : RealConverges s 0)
    (wp : ∀ t,0<w t) (up : ∀ t,0<u t) (wL : RealConverges w 0) (uL : RealConverges u M)
    (su : RealConverges (fun t=>s t/u t) 0)
    (ap : ∀ t i,0<α t i) (am : ∀ t,finSum (α t)=1)
    (tp : ∀ t i,0<Θ t i) (tm : ∀ t,finSum (Θ t)=lam t)
    (lm : ∀ t,0<lam t ∧ 0<mu t ∧ lam t+mu t=1)
    (box : ∀ t i,lam t*α t i≤2*Θ t i ∧ Θ t i≤2*(lam t*α t i))
    (ep : ∀ t,0<eta t) (cp : ∀ t,0<c t) (Cp : 0<C) (cL : RealConverges c C)
    (etaL : RealConverges (fun t=>1/eta t) 0) (etaS : RealConverges (fun t=>s t*eta t) 0)
    (leq : ∀ t,lam t=eta t*w t)
    (m0 : ∀ t,0≤massA t)
    (maj : ∀ t i,centroidRawProfile (Z t (A i))≤massA t*α t i)
    (shrA : RealConverges (fun t=>s t*s t*massA t*finSum (fun i=>α t i*centroidRawProfile (Z t (A i)))) 0)
    (room : ∀ i,RealConverges (fun t=>s t/(w t*α t i)) 0) :
    let hw := fr.2.2.2.2.2.2.2.1
    let tail : Fin 3→CentroidBlock m := Fin.cases D B
    let labels := pairSingletonJoin A tail
    let comp := fun t i=>compactSiteWeight (fun _ : Fin 1=>Z t (tail i)) 0
    let U := fun t j=>coordinates (fun i=>Z t (A i)) (Θ t) j+mu t*Z t D j
    let V := fun t=>coordinates (fun i=>Z t (B i)) (β t)
    (∀ i,good (labels i)) → Function.Injective labels →
    (∀ E,good E→(∀ i,E≠labels i)→∃ y : Fin d→R,∀ j,RealConverges (fun t=>Z t E j) (y j)) →
    (∀ i,RealConverges (fun t=>comp t i) 0) →
    (∃ v : Fin 3→Fin d→R,∀ i j,RealConverges (fun t=>comp t i*Z t (tail i) j) (v i j)) →
    (∀ t,mu t=eta t*comp t 0*c t) →
    ∃ J : Nat,RelativeScoreTail (fun t=>dot (U (t+J)) (V (t+J)))
      (fun t=>dot (orthogonalResidual (W (t+J)) (hw (t+J)) (U (t+J)))
        (orthogonalResidual (W (t+J)) (hw (t+J)) (V (t+J)))) K := by
  intro hw tail labels comp U V goodL inj finite compL heavy meq
  obtain ⟨v,vL⟩ := heavy
  let ZA := fun t i=>Z t (A i)
  let ZX := fun t i=>Z t (tail i)
  let X := fun t i=>Z t (labels i)
  let Us := fun t=>coordinates (ZA t) (α t)
  let means : Nat→Fin 4→Fin d→R := fun t=>Fin.cases (Us t) (ZX t)
  let ww : Nat→Fin 4→R := fun t=>Fin.cases (w t) (comp t)
  let gap := fun t i j=>K-dot (means t i) (means t j)
  let rel : Nat→Fin 3→R := fun t=>Fin.cases (c t) (fun _ : Fin 2=>1)
  let lim : Fin 3→R := Fin.cases C (fun _ : Fin 2=>1)
  let m' : Nat→Fin 3→R := fun t=>Fin.cases (mu t) (fun i : Fin 2=>eta t*comp t i.succ)
  let idxA : Fin 2→Fin 5 := Fin.cases 0 (fun _=>1)
  have aIdx (i : Fin 2) : labels (idxA i)=A i := by
    refine Fin.cases rfl (fun j=>?_) i
    have E : j.succ=(1:Fin 2) := Fin.ext (by have K:=j.isLt;change j.val+1=1;omega)
    rw [E];rfl
  have dIdx : labels 2=D := rfl
  have bIdx (i : Fin 2) : labels i.succ.succ.succ=B i := rfl
  have tailIdx (i : Fin 3) : labels i.succ.succ=tail i := rfl
  have ag (i : Fin 2) : good (A i) := by rw [←aIdx i];exact goodL _
  have xg (i : Fin 3) : good (tail i) := by rw [←tailIdx i];exact goodL _
  have dg : good D := dIdx ▸ goodL 2
  have neqXA (i : Fin 3) (j : Fin 2) : tail i≠A j := fun E=>by
    have H := inj ((tailIdx i).trans (E.trans (aIdx j).symm))
    have lack : (idxA j).val<2 := Fin.cases (by decide) (fun _=>by change 1<2;omega) j
    have J:=congrArg Fin.val H
    change i.val+1+1=(idxA j).val at J
    omega
  have neqAB (i j : Fin 2) : A i≠B j := by
    have H : tail j.succ≠A i := neqXA _ _
    exact Ne.symm H
  have neqDB (j : Fin 2) : D≠B j := fun H=>by
    have E := inj (dIdx.trans (H.trans (bIdx j).symm))
    have J:=congrArg Fin.val E
    change 2=j.val+1+1+1 at J
    omega
  have cap := fr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have capL t i j (h : pairSingletonGroup 3 i≠pairSingletonGroup 3 j) : dot (X t i) (X t j)≤K :=
    cap t _ _ (goodL i) (goodL j) (fun X=>h (congrArg _ (inj X)))
  have mapX t i : pairSingletonJoin (ZA t) (ZX t) i=X t i :=
    Fin.cases rfl (fun i=>Fin.cases rfl (fun _=>rfl) i) i
  have dom t := one_pair_singleton_group_cross_domination (ZA t) (ZX t) (α t) K
    (fun i=>le_of_lt (ap t i)) (am t) (fun i j h=>by rw [mapX,mapX];exact capL t i j h)
  have groupDomain : ∀ t i j,i≠j→0≤gap t i j := by
    let idx : Fin 4→Fin 5 := Fin.cases 0 (fun i : Fin 3=>i.succ.succ)
    have right i : pairSingletonGroup 3 (idx i)=i := Fin.cases rfl (fun _=>rfl) i
    intro t i j ne
    have H := (dom t (idx i) (idx j) (by rw [right,right];exact ne)).1
    rwa [right,right] at H
  have cross : ∀ i j,i≠j→∃ x,RealConverges (fun t=>ww t i*ww t j*gap t i j) x := by
    intro i j ne
    refine ⟨_,mixed_singleton_group_cross_deficits Us PA ZX w comp K 0 (fun _=>0) p v
      (fun t=>le_of_lt (wp t)) (fun t i=>le_of_lt (compact_weight_positive _ _)) wL compL base.1 vL
      (fun t i j ne=>cap t _ _ (xg i) (xg j) (fun e=>ne (Fin.succ_inj.mp (Fin.succ_inj.mp
        (inj ((tailIdx i).trans (e.trans (tailIdx j).symm)))))))
      (fun i=>base.2.2.1 (tail i) (xg i) (neqXA i)) i j ne⟩
  have box1 t i : Θ t i≤1 := by
    have H := nonnegative_finSum_term_le _ (fun j=>le_of_lt (tp t j)) i
    rw [tm] at H
    have T:=lm t
    grind only
  have shr := fr.1
  have Sfam := pair_singleton_virtual_family ZA ZX α Θ s w lam massA eta m' rel lim K
    sp sL wp (fun t=>(lm t).1) ep
    (fun t i=>Fin.cases (cp t) (fun _=>by change (0:R)<1;grind only) i)
    (fun i=>Fin.cases Cp (fun _=>by change (0:R)<1;grind only) i)
    (fun i=>Fin.cases cL (fun _=>limit_const 1) i) etaL etaS leq ap am tp box1 box m0 maj
    shrA room (fun i=>shr _ (ag i)) (fun i=>shr _ (xg i))
    (fun t i=>Fin.cases (meq t) (fun j=>by change eta t*comp t j.succ=eta t*comp t j.succ*1;grind only) i)
    groupDomain cross
  obtain ⟨zero,absorb⟩ := exterior_covering_projected_receiver_owned_zero W hw Z o good B β s u K M q QB recv
  obtain ⟨e,e0,⟨ec,eL⟩,ax⟩ := recv.2.2.2.1
  obtain ⟨C',C'p,Bd⟩ := dual_global_positive_bound_of_convergence e ec eL
  have ext i (h : pairSingletonActive i=true) :
      RelativeScoreTail (fun t=>dot (X t i) (V t)) (fun t=>dot (X t i) (QB t)) K := by
    have ni : ∀ j,labels i≠B j := by
      refine pair_singleton_fin_five_cases (fun i=>pairSingletonActive i=true→∀ j,labels i≠B j)
        (fun k _=>by rw [aIdx];exact neqAB k) (fun _=>by rw [dIdx];exact neqDB)
        (fun _ h=>by cases h) i h
    have L := recv.2.2.1 _ (goodL i) ni
    simpa only [X,V,dot_comm] using L
  have free i (h : ∀ j,o i≠labels j) :
      RealConverges (fun t=>realAbs (dot (W t i) (QB t))) 0 := by
    obtain ⟨f,fL⟩ := finite _ (fr.2.2.2.2.2.2.1 i) h
    have ne j : o i≠B j := by simpa only [bIdx] using h j.succ.succ.succ
    exact proxy_receiver_free_row_vanishes V QB (fun t=>Z t (o i)) (fun t=>W t i) s u e K M ec q f
      (fun t=>le_of_lt (sp t)) up e0 uL su eL recv.1 fL (recv.2.2.1 _ (fr.2.2.2.2.2.2.1 i) ne)
      (fun t=>ax t i ne)
  have boxMass t : finSum (fun i=>if pairSingletonActive i then pairSingletonJoin (Θ t) (m' t) i else 0)=1 := by
    rw [pair_singleton_head_mass,tm]
    exact (lm t).2.2
  have activeAxis : ∃ C:R,0≤C ∧ ∀ t i j,o i=labels j→pairSingletonActive j=true→
      realAbs (dot (W t i) (QB t))≤C*s t*(K-dot (Z t (labels j)) (V t)) := by
    refine ⟨C',le_of_lt C'p,fun t i j eq act=>?_⟩
    have H1 := ext j act
    have C0 : 0≤K-dot (Z t (labels j)) (V t) := by have H:=H1.1 t;dsimp [X] at H;grind only
    have ne k : o i≠B k := by
      rw [eq]
      refine pair_singleton_fin_five_cases (fun j=>pairSingletonActive j=true→labels j≠B k)
        (fun a _=>by rw [aIdx];exact neqAB a k) (fun _=>by rw [dIdx];exact neqDB k)
        (fun _ h=>by cases h) j act
    have B0 := realAbs_bounds (e t)
    have B1 := Bd t
    have Y := mul_le_mul_of_nonneg_right (show e t≤C' by grind only) (mul_nonneg (le_of_lt (sp t)) C0)
    have E := ax t i ne
    change realAbs (dot (W t i) (QB t))≤s t*e t*(K-dot (V t) (Z t (o i))) at E
    rw [eq,dot_comm (V t)] at E
    exact le_trans E (by grind only)
  have inactiveAxis : ∀ t i j,o i=labels j→pairSingletonActive j=false→dot (W t i) (QB t)=0 := by
    intro t i j eq act
    apply zero t i
    refine pair_singleton_fin_five_cases (fun j=>o i=labels j→pairSingletonActive j=false→∃ k,o i=B k)
      (fun a _ h=>by cases a using Fin.cases <;> cases h) (fun _ h=>by cases h)
      (fun k H _=>⟨k,H.trans (bIdx k)⟩) j eq act
  have eN : (fun t i=>centroidRawProfile (pairSingletonJoin (ZA t) (ZX t) i))=
        (fun t i=>centroidRawProfile (Z t (labels i))) := by
    funext t i
    rw [mapX]
  obtain ⟨J,E⟩ := physical_labelled_virtual_proxy W Z o good s K H Q S G K0 fr
    labels goodL inj (pairSingletonGroup 3) pairSingletonActive
    (fun t=>pairSingletonJoin (α t) (fun _ : Fin 3=>1))
    (fun t=>pairSingletonJoin (Θ t) (m' t)) ww
    (fun t=>Fin.cases (lam t) (m' t))
    (fun t=>Fin.cases (massA t) (fun i=>centroidRawProfile (ZX t i)))
    (fun t=>Fin.cases (finSum (fun i=>α t i*centroidRawProfile (ZA t i))) (fun i=>centroidRawProfile (ZX t i))) gap
    V QB ext activeAxis inactiveAxis (fun i h=>finite _ (fr.2.2.2.2.2.2.1 i) h) free boxMass
    (by simpa only [eN] using Sfam)
    (fun t i j ne=>by simpa only [mapX] using (dom t i j ne).2) absorb
  refine ⟨J,?_⟩
  have eq (t : Nat) : coordinates (maskOwnerSource pairSingletonActive (fun i=>Z t (labels i)))
      (pairSingletonJoin (Θ t) (m' t))=U t := by
    have F : (fun i=>Z t (labels i))=pairSingletonJoin (ZA t) (ZX t) := funext (fun i=>(mapX t i).symm)
    rw [F,pair_singleton_head_coordinates]
    rfl
  simpa only [eq] using E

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
