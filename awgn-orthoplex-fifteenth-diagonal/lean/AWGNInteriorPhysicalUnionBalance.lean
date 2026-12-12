import AWGNFourInteriorUnionFrame
import AWGNFourInteriorDeficitRates
import AWGNInteriorPrimaryRateRoom
import AWGNInteriorThreeScoreBalance
import AWGNGeneralMacroDeficitLimit

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent)
open AwgnFieldToolkit (mul_nonneg mul_pos le_of_lt mul_le_mul_of_nonneg_left le_trans)

theorem dot_four_source_mix {d : Nat} (e : Fin d→R)
    (A B : Fin 2→Fin d→R) (a b : Fin 2→R) :
    dot e (coordinates (fourSource A B) (fourSource a b))=
      a 0*dot e (A 0)+a 1*dot e (A 1)+b 0*dot e (B 0)+b 1*dot e (B 1) := by
  rw [AwgnFieldProjection.dot_coordinates,AwgnFieldProjection.finSum_partition (m:=2) (k:=2)]
  simp only [fourSource,Fin.addCases_left,Fin.addCases_right,AwgnFieldProjection.finSum_succ,
    AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero]
  have S : ((0:Fin 1).succ:Fin 2)=1 := rfl
  rw [S]
  grind only

private theorem converging_eventually_upper_nonnegative_constant (f : Nat→R) (v : R)
    (h : RealConverges f v) : ∃ C:R,0≤C ∧ ∃ N,∀ t,N≤t→f t≤C := by
  obtain ⟨N,H⟩ := h 1 (by grind only)
  exact ⟨realAbs v+1,by have A:=(realAbs_bounds v).1;grind only,N,fun t nt=>by
    have A:=(realAbs_bounds v).2.2
    have B:=(H t nt).1
    grind only⟩

set_option maxHeartbeats 1900000 in
/-- Strict interior case: construct the positive four-source balance on
the union of all their actual moving owner axes, and supply every
physical ordered deficit rate needed by the projection transfer. -/
theorem interior_physical_union_balance {m n k d : Nat}
    (W : Nat→Fin n→Fin d→R) (W0 : Fin n→Fin d→R)
    (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (Z : Nat→CentroidBlock m→Fin d→R) (o : Fin n→CentroidBlock m) (good : CentroidBlock m→Prop)
    (A B : Fin 2→CentroidBlock m) (ag : ∀ i,good (A i)) (bg : ∀ i,good (B i))
    (srcInj : ∀ i j,fourSource A B i=fourSource A B j→i=j)
    (s : Nat→R) (K H Q S G : R) (K0 : 0≤K)
    (frame : PhysicalMixedFrameTail Z W o good s K H Q S G)
    (old : Fin k→Fin n) (oldOwn : ∀ i,∃ j,o (old i)=A j)
    (ho : ∀ t,CoordinateIndependent (fun i=>W t (old i)))
    (α : Nat→Fin 2→R) (LA w a : Nat→R)
    (ap : ∀ t i,0<α t i) (am : ∀ t,finSum (α t)=1)
    (la0 : ∀ t,0≤LA t) (wp : ∀ t,0<w t) (wl : RealConverges w 0)
    (a0 : ∀ t,0≤a t) (al : RealConverges a 0)
    (bal : ∀ t i,centroidRawProfile (Z t (A i))≤LA t*α t i)
    (oldBudget : RealConverges (fun t=>s t*s t*LA t*finSum (fun i=>α t i*centroidRawProfile (Z t (A i)))) 0)
    (vA vB : Fin 2→Fin d→R) (v : Fin d→R) (c : R) (β : Fin 2→R)
    (cp : 0<c) (opp : ∀ j,vA 1 j= -(c*vA 0 j)) (vAp : 0<dot (vA 0) (vA 0))
    (vN : ∃ j,v j≠0) (vNorm : ∀ i,dot (W0 i) v=0)
    (perp : ∀ i,dot (vA 0) (vB i)=0)
    (det : 0<dot (vB 0) (vB 0)*dot (vB 1) (vB 1)-dot (vB 0) (vB 1)*dot (vB 0) (vB 1))
    (bp : ∀ i,0<β i) (decomp : ∀ j,v j= -(β 0*vB 0 j+β 1*vB 1 j)) :
    let u := fun t D=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0
    let U := fun t=>coordinates (fun i=>Z t (A i)) (α t)
    let P := fun t=>orthogonalResidual (fun i=>W t (old i)) (ho t) (U t)
    let Aa := fun t i=>orthogonalResidual (fun j=>W t (old j)) (ho t) (Z t (A i))
    (∀ i j,RealConverges (fun t=>u t (A i)*Z t (A i) j) (vA i j)) →
    (∀ i j,RealConverges (fun t=>u t (B i)*Z t (B i) j) (vB i j)) →
    (∀ i,RealConverges (fun t=>u t (B i)) 0) →
    (∀ j,RealConverges (fun t=>w t*P t j) (v j)) →
    (∀ t,dot (Aa t 0) (P t)=0) →
    (∀ t i,realAbs (dot (U t) (Z t (B i))-dot (P t) (Z t (B i)))≤a t*(K-dot (U t) (Z t (B i)))) →
    ∃ l : Nat,∃ p : Fin l→Fin n,∃ ρ : Fin l→Fin 4,
      (∀ i,o (p i)=fourSource A B (ρ i)) ∧ (∀ i j,p i=p j→i=j) ∧
      (∀ i,(∃ j,o i=fourSource A B j)→∃ h,p h=i) ∧
      ∃ h1 : ∀ t,CoordinateIndependent (fun i=>W t (p i)),
      ∃ J : Nat,∃ γ : Nat→Fin 4→R,
      (∀ t i,0<γ t i) ∧ (∀ t,finSum (γ t)=1) ∧
      let X := fun t i=>Z t (fourSource A B i)
      let Y := fun t i=>orthogonalResidual (fun j=>W t (p j)) (h1 t) (X t i)
      let RefE := fun t j=>u t (A 0)*Aa t 0 j
      let RefB := fun t i j=>u t (B i)*Y t (Fin.natAdd 2 i) j
      (∀ j,RealConverges (fun t=>RefE t j) (vA 0 j)) ∧
      (∀ i j,RealConverges (fun t=>RefB t i j) (vB i j)) ∧
      (∀ t,dot (RefE (t+J)) (coordinates (Y (t+J)) (γ t))=0) ∧
      (∀ t i,dot (RefB (t+J) i) (coordinates (Y (t+J)) (γ t))=0) ∧
      (∀ i j,RealConverges (fun t=>s (t+J)*s (t+J)*zeroSelfDeficit (X (t+J)) K i j*γ t j/γ t i) 0) := by
  classical
  intro u U P Aa aL bL uw pL first err
  let src := fourSource A B
  have sourceGood i : good (src i) := Fin.addCases (m:=2) (n:=2) (fun i=>by simpa only [src,fourSource_left] using ag i) (fun i=>by simpa only [src,fourSource_right] using bg i) i
  have frameCopy := frame
  obtain ⟨shr,s0,_,_,_,_,_,wi,_,_,_,_,_,_,_,_,cap⟩ := frame
  have oldSrc i : ∃ j,o (old i)=src j := by
    obtain ⟨j,h⟩ := oldOwn i
    exact ⟨Fin.castAdd 2 j,by simpa only [src,fourSource_left] using h⟩
  obtain ⟨l,p,ρ,po,pi,cover,orig,h1⟩ := selected_union_owner_frame W wi o src old oldSrc
  have oi : ∀ i j,old i=old j→i=j := independent_pullback_indices_injective (W 0) old (ho 0)
  obtain ⟨_,oldLim⟩ := physical_union_normalized_limits W W0 WL Z o good s K H Q S G frameCopy
    old old oi (fun i=>⟨i,rfl⟩) ho ho U w v vNorm pL
  obtain ⟨newMacroL,newLim⟩ := physical_union_normalized_limits W W0 WL Z o good s K H Q S G frameCopy
    old p pi orig ho h1 U w v vNorm pL
  let X := fun t i=>Z t (src i)
  let Y := fun t i=>orthogonalResidual (fun j=>W t (p j)) (h1 t) (X t i)
  let Ah := fun t (i : Fin 2)=>Y t (Fin.castAdd 2 i)
  let Bh := fun t (i : Fin 2)=>Y t (Fin.natAdd 2 i)
  let P' := fun t=>orthogonalResidual (fun j=>W t (p j)) (h1 t) (U t)
  let RefE := fun t j=>u t (A 0)*Aa t 0 j
  let RefB := fun t i j=>u t (B i)*Bh t i j
  have AL i j : RealConverges (fun t=>u t (A i)*Aa t i j) (vA i j) :=
    oldLim _ (ag i) _ (aL i) j
  have AL' i j : RealConverges (fun t=>u t (A i)*Ah t i j) (vA i j) :=
    by simpa only [Ah,Y,X,src,fourSource_left] using newLim _ (ag i) _ (aL i) j
  have BL i j : RealConverges (fun t=>u t (B i)*Bh t i j) (vB i j) :=
    by simpa only [Bh,Y,X,src,fourSource_right] using newLim _ (bg i) _ (bL i) j
  have uPos t D : 0<u t D := compact_weight_positive _ _
  have rate D (dg : good D) : RealConverges (fun t=>s t/u t D) 0 := by
    have Eq : (fun t=>s t/u t D)=(fun t=>s t*centroidRawProfile (Z t D)) := by
      funext t
      have A : u t D*centroidRawProfile (Z t D)=1 := compact_weight_profile_mass _ _
      have B : (s t/u t D)*u t D=s t := AwgnFieldToolkit.div_mul_cancel (by have H:=uPos t D;grind only)
      grind only
    rw [Eq];exact shr _ dg
  have firstR t : dot (RefE t) (P t)=0 := by
    unfold RefE
    rw [dot_scale_left_real,first,AwgnFieldToolkit.mul_zero]
  obtain ⟨room,buffer⟩ := interior_primary_pair_rate_room Aa Ah P RefE α (fun t i=>u t (A i)) w s
    vA v c wp (fun t i=>uPos t _) ap am cp opp vAp vN AL AL' pL (AL 0) (fun t=>by unfold P U;rw [weighted_projection_residual_commute]) firstR
    (fun i=>rate _ (ag i))
  have mix t j : P' t j=α t 0*Ah t 0 j+α t 1*Ah t 1 j := by
    unfold P' U
    rw [weighted_projection_residual_commute]
    unfold coordinates
    rw [AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_succ,
      AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero]
    rfl
  have aProj i : ∀ j,vA i j=(if i=0 then vA 0 j else (-c)*vA 0 j) := by
    refine Fin.cases ?_ (fun i=>?_) i
    · intro j;simp
    · intro j
      have I : i.succ=(1:Fin 2) := Fin.ext (by change i.val+1=1;have H:=i.isLt;omega)
      rw [I]
      have J := opp j
      simp only [show (1:Fin 2)≠0 by decide,ite_false]
      grind only
  have orthB k i : dot (vB k) (vA i)=0 := by
    by_cases h : i=0
    · rw [h,dot_comm,perp]
    · have eq : vA i=(fun j=>(-c)*vA 0 j) := by funext j;rw [aProj,ite_eq_right h]
      rw [eq,dot_scale_right_real,dot_comm,perp,AwgnFieldToolkit.mul_zero]
  have va1 : dot (vA 0) (vA 1)<0 := by
    have Q : vA 1=(fun j=>(-c)*vA 0 j) := by funext j;rw [opp];grind only
    rw [Q,dot_scale_right_real]
    have P := mul_pos cp vAp
    grind only
  obtain ⟨J,θ,r,θB,θR,rL,ex⟩ := interior_first_macro_three_score_balance Ah Bh P' RefE
    (fun t=>RefB t 0) (fun t=>RefB t 1) (vA 0) (vB 0) (vB 1) v α
    (fun t i=>u t (A i)) (fun t i=>u t (B i)) w β vA ap (fun t i=>uPos t _) (fun t i=>uPos t _) wp
    (AL 0) (BL 0) (BL 1) AL'
    (fun i j=>by
      refine Fin.cases (BL 0 j) (fun h=>?_) i
      have E : h.succ=(1:Fin 2) := Fin.ext (by change h.val+1=1;have H:=h.isLt;omega)
      rw [E]
      exact BL 1 j)
    newMacroL mix vAp va1 (orthB 0) (orthB 1) (perp 0) (perp 1) det bp decomp buffer
  let γ := fun t=>normalizedWeights (fourSource (θ t) (r t))
  have γp t i : 0<fourSource (θ t) (r t) i :=
    Fin.addCases (m:=2) (n:=2) (fun i=>by simpa only [fourSource_left] using (θR t i).1) (fun i=>by simpa only [fourSource_right] using (θR t i).2) i
  have mass t : 0<finSum (fourSource (θ t) (r t)) := positive_weight_mass _ (by omega) (γp t)
  have pos t i : 0<γ t i := by
    have P := mul_pos (γp t i) (inverse_positive_of_positive _ (mass t))
    dsimp [γ,normalizedWeights]
    grind only
  have wγ t i : γ t i*finSum (fourSource (θ t) (r t))=fourSource (θ t) (r t) i :=
    AwgnFieldToolkit.div_mul_cancel (by have H:=mass t;grind only)
  have exactTest t i :
      dot (threeScoreTests (RefE (t+J)) (RefB (t+J) 0) (RefB (t+J) 1) i)
        (coordinates (Y (t+J)) (γ t))=0 := by
    let T := threeScoreTests (RefE (t+J)) (RefB (t+J) 0) (RefB (t+J) 1)
    have Z := ex t (t+J) i rfl
    have YY : Y (t+J)=fourSource (Ah (t+J)) (Bh (t+J)) := by
      funext i
      exact Fin.addCases (m:=2) (n:=2) (fun j=>by rw [fourSource_left])
        (fun j=>by rw [fourSource_right]) i
    change dot (T i) _=0
    rw [YY]
    have E : coordinates (Y (t+J)) (fourSource (θ t) (r t))=
        (fun j=>finSum (fourSource (θ t) (r t))*coordinates (Y (t+J)) (γ t) j) := by
      funext j
      unfold coordinates
      rw [←AwgnFieldProjection.finSum_scale]
      have H : (fun i=>finSum (fourSource (θ t) (r t))*(γ t i*Y (t+J) i j))=
        (fun i=>fourSource (θ t) (r t) i*Y (t+J) i j) := by
        funext i;have HH:=wγ t i;grind only
      rw [H]
    have Z0 : dot (T i) (coordinates (Y (t+J)) (fourSource (θ t) (r t)))=0 := by
      rw [YY,dot_four_source_mix]
      exact Z
    rw [E,dot_scale_right_real,YY] at Z0
    by_cases H : dot (T i) (coordinates (fourSource (Ah (t+J)) (Bh (t+J))) (γ t))=0
    · exact H
    · by_cases pos : 0<dot (T i) (coordinates (fourSource (Ah (t+J)) (Bh (t+J))) (γ t))
      · have I := mul_pos (mass t) pos;grind only
      · have I := mul_pos (mass t) (show 0< -(dot (T i) (coordinates (fourSource (Ah (t+J)) (Bh (t+J))) (γ t))) by grind only)
        grind only
  refine ⟨l,p,ρ,po,pi,cover,h1,J,γ,pos,fun t=>normalized_weights_mass_one _ (mass t),AL 0,BL,
    fun t=>exactTest t 0, fun t (i : Fin 2)=>by
      refine Fin.cases (exactTest t 1) (fun j=>?_) i
      have E : j.succ=(1:Fin 2) := Fin.ext (by change j.val+1=1;have H:=j.isLt;omega)
      rw [E]
      exact exactTest t 2,?_⟩
  -- Weighted raw deficits of the first macro control each cross term separately.
  have rawCap t i j (e : i≠j) : dot (X t i) (X t j)≤K :=
    cap t _ _ (sourceGood i) (sourceGood j) (fun h=>e (srcInj _ _ h))
  have abCap t i j : dot (Z t (A i)) (Z t (B j))≤K := by
    have E : Fin.castAdd 2 i≠Fin.natAdd 2 j := by
      intro h
      have Q:=congrArg (fun v:Fin 4=>v.val) h
      change i.val=2+j.val at Q
      omega
    simpa only [X,src,fourSource_left,fourSource_right] using rawCap t _ _ E
  have abBound i j : ∃ C : R,0≤C ∧ ∃ N,∀ t,N≤t→
      w t*α t i*u t (B j)*(K-dot (Z t (A i)) (Z t (B j)))≤C := by
    have L := macro_deficit_product_limit_general U P (fun t=>Z t (B j)) w (fun t=>u t (B j)) a
      K v (vB j) wl (uw j) (fun t=>le_of_lt (wp t)) (fun t=>le_of_lt (uPos t _)) al a0 pL (bL j)
      (fun t=>centroid_dot_cap _ _ _ K (am t) (fun i=>le_of_lt (ap t i)) (fun i=>abCap t i j)) (fun t=>err t j)
    obtain ⟨C,C0,N,Bound⟩ := converging_eventually_upper_nonnegative_constant _ _ L
    refine ⟨C,C0,N,fun t nt=>?_⟩
    let D := fun i=>K-dot (Z t (A i)) (Z t (B j))
    have D0 i : 0≤D i := by have J := abCap t i j;dsimp [D];grind only
    have S := finite_sum_entry_le (fun i=>α t i*D i) (fun i=>mul_nonneg (le_of_lt (ap t i)) (D0 i)) i
    have eq : finSum (fun i=>α t i*D i)=K-dot (U t) (Z t (B j)) := by
      rw [dot_comm]
      unfold U
      rw [AwgnFieldProjection.dot_coordinates]
      have E : (fun i=>α t i*D i)=
          (fun i=>K*α t i-α t i*dot (Z t (B j)) (Z t (A i))) := by funext i;unfold D;rw [dot_comm];grind only
      rw [E,AwgnFieldProjection.finSum_sub,AwgnFieldProjection.finSum_scale,am,Lean.Grind.Semiring.mul_one]
    rw [eq] at S
    have Q := mul_le_mul_of_nonneg_left S (mul_nonneg (le_of_lt (wp t)) (le_of_lt (uPos t (B j))))
    have P := Bound t nt
    dsimp [D] at Q
    grind only
  have bbBound i j : ∃ C:R,0≤C ∧ ∃ N,∀ t,N≤t→
      u t (B i)*u t (B j)*zeroSelfDeficit (fun j=>Z t (B j)) K i j≤C := by
    by_cases eq : i=j
    · exact ⟨0,AwgnFieldToolkit.le_refl,0,fun t _=>by rw [zeroSelfDeficit,ite_eq_left eq,AwgnFieldToolkit.mul_zero];exact AwgnFieldToolkit.le_refl⟩
    · have D := limit_dot _ _ _ _ (bL i) (bL j)
      have E : (fun t=>dot (fun j=>u t (B i)*Z t (B i) j) (fun i=>u t (B j)*Z t (B j) i))=
        (fun t=>u t (B i)*u t (B j)*dot (Z t (B i)) (Z t (B j))) := by
        funext t;rw [dot_scale_left_real,dot_scale_right_real];grind only
      rw [E] at D
      have KL := limit_mul _ _ _ _ (limit_mul _ _ _ _ (uw i) (uw j)) (limit_const K)
      rw [AwgnFieldToolkit.zero_mul,AwgnFieldToolkit.zero_mul] at KL
      have P := limit_sub _ _ _ _ KL D
      have S : (fun t=>u t (B i)*u t (B j)*K-u t (B i)*u t (B j)*dot (Z t (B i)) (Z t (B j)))=
        (fun t=>u t (B i)*u t (B j)*zeroSelfDeficit (fun j=>Z t (B j)) K i j) := by
        funext t;rw [zeroSelfDeficit,ite_eq_right eq];grind only
      rw [S] at P
      exact converging_eventually_upper_nonnegative_constant _ _ P
  have After (f : Nat→R) (x : R) (h : RealConverges f x) :=
    convergence_after_common_tail _ _ h J
  have shiftAB i j : ∃ C:R,0≤C ∧ ∃ N,∀ t,N≤t→
      w (t+J)*α (t+J) i*u (t+J) (B j)*(K-dot (Z (t+J) (A i)) (Z (t+J) (B j)))≤C := by
    obtain ⟨C,C0,N,Q⟩ := abBound i j
    exact ⟨C,C0,N,fun t h=>Q _ (by omega)⟩
  have shiftBB i j : ∃ C:R,0≤C ∧ ∃ N,∀ t,N≤t→u (t+J) (B i)*u (t+J) (B j)*
      zeroSelfDeficit (fun j=>Z (t+J) (B j)) K i j≤C := by
    obtain ⟨C,C0,N,Q⟩ := bbBound i j
    exact ⟨C,C0,N,fun t h=>Q _ (by omega)⟩
  have rates := four_interior_ordered_gap_rates (fun t i=>Z (t+J) (A i)) (fun t i=>Z (t+J) (B i))
    (fun t=>α (t+J)) θ r (fun t i=>u (t+J) (B i)) (fun t=>w (t+J)) (fun t=>s (t+J)) (fun t=>LA (t+J))
    K K0 (fun t=>s0 _) (fun t=>la0 _) (fun t=>ap _) (fun t i=>(θR t i).1) (fun t i=>(θR t i).2)
    (fun t i=>uPos _ _) (fun t=>wp _) (fun t i=>(θB t i).1) (fun t i=>(θB t i).2)
    (fun t=>bal _) (After _ _ oldBudget) (fun t i j ne=>by
      have E : fourSource (fun i=>Z (t+J) (A i)) (fun i=>Z (t+J) (B i))=X (t+J) := by
        funext i;exact Fin.addCases (m:=2) (n:=2) (fun j=>by simp only [X,src,fourSource_left]) (fun j=>by simp only [X,src,fourSource_right]) i
      rw [E];exact rawCap _ _ _ ne)
    (fun i=>After _ _ (room i)) (fun i=>After _ _ (rate _ (bg i))) β bp rL shiftAB shiftBB
  intro i j
  have E t : fourSource (fun i=>Z (t+J) (A i)) (fun i=>Z (t+J) (B i))=X (t+J) := by
    funext i;exact Fin.addCases (m:=2) (n:=2) (fun j=>by simp only [X,src,fourSource_left]) (fun j=>by simp only [X,src,fourSource_right]) i
  simpa only [E] using rates i j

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
