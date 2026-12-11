import AWGNPairRegularVirtualMaskedCore
namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt mul_pos div_mul_cancel)

set_option maxHeartbeats 9400000 in
theorem pair_regular_virtual_physical_coefficient_packet {m n d b : Nat}
    (W : Nat→Fin n→Fin d→R)
    (Z : Nat→CentroidBlock m→Fin d→R) (o : Fin n→CentroidBlock m) (good : CentroidBlock m→Prop)
    (A : Fin 2→CentroidBlock m) (B : Fin b→CentroidBlock m)
    (ag : ∀ i,good (A i)) (bg : ∀ i,good (B i))
    (inj : Function.Injective (pairRegularSites A B))
    (M0 : R) (M0p : 0≤M0)
    (covers : ∀ t i,(∀ j,o i≠pairRegularSites A B j)→centroidRawProfile (Z t (o i))≤M0)
    (s w LA : Nat→R) (α α' : Nat→Fin 2→R) (β βhat z : Nat→Fin b→R)
    (K H Q S G : R) (fr : PhysicalMixedFrameTail Z W o good s K H Q S G)
    (sp : ∀ t,0<s t) (wp : ∀ t,0<w t) (zp : ∀ t i,0<z t i) (βp : ∀ t i,0<βhat t i) (β0 : ∀ t i,0≤β t i) (βle : ∀ t i,β t i≤βhat t i)
    (ap : ∀ t i,0<α t i) (ap' : ∀ t i,0<α' t i) (am : ∀ t,finSum (α t)=1)
    (lo : ∀ t i,α t i≤2*α' t i) (hi : ∀ t i,α' t i≤2*α t i)
    (c aDef : Fin b→R) (v : Fin b→Fin d→R) (cp : ∀ i,0<c i)
    (LA0 : ∀ t,0≤LA t)
    (major : ∀ t i,centroidRawProfile (Z t (A i))≤LA t*α t i)
    (shr : RealConverges (fun t=>s t*s t*LA t*finSum (fun i=>α t i*centroidRawProfile (Z t (A i)))) 0)
    (sL : RealConverges s 0) (wL : RealConverges w 0) (zL : ∀ i,RealConverges (fun t=>z t i) 0)
    (rw : RealConverges (fun t=>s t/w t) 0)
    (ra : ∀ i,RealConverges (fun t=>s t/(w t*α t i)) 0)
    (rz : ∀ i,RealConverges (fun t=>s t/z t i) 0)
    (rL : ∀ i,RealConverges (fun t=>w t*βhat t i/z t i) (c i))
    (AB : ∀ j,RealConverges (fun t=>w t*z t j*(K-dot (coordinates (fun i=>Z t (A i)) (α t)) (Z t (B j)))) (aDef j))
    (vL : ∀ i j,RealConverges (fun t=>z t i*Z t (B i) j) (v i j))
    (canonical : ∀ t i,z t i*centroidRawProfile (Z t (B i))=1) :
    let X := fun t i=>Z t (pairRegularSites A B i)
    let hw := fr.2.2.2.2.2.2.2.1
    let raw := fun t=>pairRegularSites (α' t) (β t)
    let ref := fun t=>pairRegularSites (α' t) (βhat t)
    let θ := fun t i=>ref t i/finSum (raw t)
    let η := fun t i=>raw t i/finSum (raw t)
    let Owner := fun i=>virtualOwnerTag (pairRegularSites A B) (o i)
    let ρ := mixedOwnerRadius Owner s θ
    let U := fun t=>coordinates (X t) (η t)
    ∃ J : Nat,∃ e : Nat→R,(∀ t,0≤e t) ∧ RealConverges e 0 ∧
      ∀ t i,realAbs (projectionCoefficients (W (t+J)) (hw (t+J)) (U (t+J)) i)≤e t*ρ (t+J) i := by
  intro X hw raw ref θ η Owner ρ U
  let M := fun t=>1+finSum (βhat t)
  let L := fun t=>finSum (raw t)
  let N := fun t i=>centroidRawProfile (X t i)
  have norm t := pair_regular_masked_normalization (α t) (α' t) (β t) (βhat t) (am t) (ap' t) (β0 t)
    (βp t) (βle t) (lo t) (hi t)
  have capAB t i j : dot (Z t (A i)) (Z t (B j))≤K := by
    have ne : A i≠B j := by
      intro h
      have h' : pairRegularSites A B (pairRegularA i)=pairRegularSites A B (pairRegularB j) := by
        simpa only [pairRegular_A,pairRegular_B] using h
      have h'' := congrArg Fin.val (inj h')
      change i.val=2+j.val at h''
      have I := i.isLt
      omega
    exact fr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 t _ _ (ag i) (bg j) ne
  have SX t : pairRegularSites (fun i=>Z t (A i)) (fun i=>Z t (B i))=X t := by
    funext i
    refine Fin.addCases (motive:=fun i=>pairRegularSites (fun i=>Z t (A i)) (fun i=>Z t (B i)) i=X t i) ?_ ?_ i
    · intro i;change pairRegularSites (fun i=>Z t (A i)) _ (pairRegularA i)=X t (pairRegularA i)
      simp only [X,pairRegular_A]
    · intro i;change pairRegularSites (fun i=>Z t (A i)) _ (pairRegularB i)=X t (pairRegularB i)
      simp only [X,pairRegular_B]
  have SN t i : pairRegularSites (fun i=>centroidRawProfile (Z t (A i)))
      (fun i=>centroidRawProfile (Z t (B i))) i=centroidRawProfile (X t i) := by
    refine Fin.addCases (motive:=fun i=>pairRegularSites (fun i=>centroidRawProfile (Z t (A i)))
      (fun i=>centroidRawProfile (Z t (B i))) i=centroidRawProfile (X t i)) ?_ ?_ i
    · intro i;change pairRegularSites (fun i=>centroidRawProfile (Z t (A i))) _ (pairRegularA i)=centroidRawProfile (X t (pairRegularA i))
      simp only [X,pairRegular_A]
    · intro i;change pairRegularSites (fun i=>centroidRawProfile (Z t (A i))) _ (pairRegularB i)=centroidRawProfile (X t (pairRegularB i))
      simp only [X,pairRegular_B]
  have sh := pair_regular_full_support_sharp (fun t i=>Z t (A i)) (fun t i=>Z t (B i))
    α α' z βhat s w K c aDef v ap ap' βp wp zp cp am lo hi capAB AB zL vL ra rz rL
  have ⟨co,free⟩ := pair_regular_full_support_free_coarse s w LA (fun t i=>centroidRawProfile (Z t (A i)))
    α α' (fun t i=>centroidRawProfile (Z t (B i))) z βhat c sp wp zp βp cp ap am lo hi LA0
    (fun t i=>site_profile_ge_one (fun _ : Fin 1=>Z t (A i)) 0)
    (fun t i=>centroid_raw_profile_nonneg _) major shr sL wL zL rw rz rL (fun i=>fr.1 _ (bg i))
  have gl : ∀ i,good (pairRegularSites A B i) := by
    refine Fin.addCases (motive:=fun i=>good (pairRegularSites A B i)) ?_ ?_
    · intro i;change good (pairRegularSites A B (pairRegularA i));simpa only [pairRegular_A] using ag i
    · intro i;change good (pairRegularSites A B (pairRegularB i));simpa only [pairRegular_B] using bg i
  have shrZ i : RealConverges (fun t=>s t*N t i) 0 := fr.1 _ (gl i)
  have Lp t := (norm t).1
  have Llo t := (norm t).2.1
  have Lhi t := (norm t).2.2.1
  have Mp t := (norm t).2.2.2.1
  have uP t i := (norm t).2.2.2.2.1 i
  have tp t i := (norm t).2.2.2.2.2.1 i
  have η0 t i := (norm t).2.2.2.2.2.2.1 i
  have ηθ t i := (norm t).2.2.2.2.2.2.2.1 i
  have weighted : ∀ i,RealConverges (fun t=>s t*N t i*θ t i) 0 := by
    refine Fin.addCases (motive:=fun i=>RealConverges (fun t=>s t*N t i*θ t i) 0) ?_ ?_
    · intro i
      change RealConverges (fun t=>s t*N t (pairRegularA i)*θ t (pairRegularA i)) 0
      simp only [N,X,θ,ref,pairRegular_A]
      apply pair_regular_virtual_weighted_profile_limit s (fun t=>centroidRawProfile (Z t (A i))) (fun t=>α' t i) L
        (fun t=>le_of_lt (sp t)) (fun _=>centroid_raw_profile_nonneg _) (fun t=>le_of_lt (ap' t i)) Lp Llo
      have P := dual_scale_const_limit _ 2 (fr.1 _ (ag i))
      apply scaled_bound_limit_zero _ _ P
      · exact fun t=>AwgnFieldToolkit.mul_nonneg
          (AwgnFieldToolkit.mul_nonneg (le_of_lt (sp t)) (centroid_raw_profile_nonneg _)) (le_of_lt (ap' t i))
      · intro t
        have aa := nonnegative_finSum_term_le (α t) (fun j=>le_of_lt (ap t j)) i
        rw [am t] at aa
        have H := hi t i
        have H' : α' t i≤2 := by grind only
        have P := AwgnFieldToolkit.mul_le_mul_of_nonneg_left H'
          (AwgnFieldToolkit.mul_nonneg (le_of_lt (sp t)) (centroid_raw_profile_nonneg (Z t (A i))))
        grind only
    · intro i
      change RealConverges (fun t=>s t*N t (pairRegularB i)*θ t (pairRegularB i)) 0
      simp only [N,X,θ,ref,pairRegular_B]
      exact virtual_regular_profile_vanish s w z (fun t i=>centroidRawProfile (Z t (B i)))
        βhat L c sp wp zp (fun _ _=>centroid_raw_profile_nonneg _) (fun t j=>le_of_lt (βp t j))
        Lp Llo canonical rw rL i
  have Ow i j (e : Owner i=some j) : o i=pairRegularSites A B j := virtual_owner_some_label _ _ _ e
  have no i (e : Owner i=none) := virtual_owner_none_outside _ _ e
  have ff := fr
  obtain ⟨_,_,H0,Q0,S0,G0,_,_,_,_,_,gc,xc,_,gs,xs,_⟩ := ff
  let Nw := fun t i=>centroidRawProfile (Z t (o i))
  exact pair_regular_virtual_masked_coefficient_core W hw X Owner s ref η θ N Nw L M H Q G S M0 K
    H0 Q0 G0 S0 M0p sp Lp Mp uP η0 tp ηθ (fun _ _=>rfl) Lhi
    (fun _ _=>centroid_raw_profile_nonneg _) (fun _ _=>centroid_raw_profile_nonneg _)
    (fun t i j e=>by dsimp [Nw,N,X];rw [Ow i j e]) (fun t i e=>covers t i (no i e)) gc
    (fun t i j=>by rw [AwgnFieldProjection.dot_comm];have E:=xc t _ (gl i) j;dsimp [Nw,N,X];grind only)
    (fun t i j a b ia jb ne=>by
      have H := gs t i j (fun h=>ne (inj ((Ow i a ia).symm.trans (h.trans (Ow j b jb)))))
      rwa [Ow i a ia,Ow j b jb] at H)
    (fun t i j a ja ne=>by
      have H := xs t j _ (gl i) (fun h=>ne (inj ((Ow j a ja).symm.trans h)))
      rwa [Ow j a ja] at H)
    sL shrZ weighted (by simpa only [SN,N,ref] using co) (by simpa only [SX,ref] using sh)
    (by simpa only [SN,N,M,ref] using free)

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
