import AWGNPhysicalCenteredSimplexPacketFive
import AWGNCenteredCoverRawSiteCalibration
import AWGNManyCenteredGroupsFlatRates
import AWGNFourInteriorUnionFrame

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum)
open AwgnFieldToolkit (le_of_lt)

structure PhysicalFlatCenteredGroup {m n a d : Nat}
    (W : Nat→Fin n→Fin d→R) (Z : Nat→CentroidBlock m→Fin d→R)
    (o : Fin n→CentroidBlock m) (good : CentroidBlock m→Prop)
    (A : Fin (a+1)→CentroidBlock m) (s : Nat→R) (K H Q S G : R)
    (fr : PhysicalMixedFrameTail Z W o good s K H Q S G)
    (v : CentroidBlock m→Fin d→R) where
  α : Nat→Fin (a+1)→R
  ap : ∀ t i,0<α t i
  am : ∀ t,finSum (α t)=1
  w : Nat→R
  wp : ∀ t,0<w t
  wz : RealConverges w 0
  head : Fin d→R
  own : Nat→Fin d→R
  ownL : ∀ j,RealConverges (fun t=>w t*own t j) (head j)
  macroL : ∀ j,RealConverges (fun t=>w t*coordinates
    (fun i=>orthogonalResidual (W t) (fr.2.2.2.2.2.2.2.1 t) (Z t (A i))) (α t) j) (head j)
  within : ∀ i j,RealConverges (fun t=>s t*s t*
    zeroSelfDeficit (fun i=>Z t (A i)) K i j*α t j/α t i) 0
  room : ∀ i,RealConverges (fun t=>s t/(w t*α t i)) 0
  rawL : ∀ i j,RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Z t (A i)) 0*
    orthogonalResidual (W t) (fr.2.2.2.2.2.2.2.1 t) (Z t (A i)) j) (v (A i) j)
  rawBound : ∀ i,∃ M:R,0≤M ∧ ∃ N,∀ t,N≤t→realAbs
    (compactSiteWeight (fun _ : Fin 1=>Z t (A i)) 0/(w t*α t i))≤M

noncomputable def PhysicalFlatCenteredGroup.ofCovering {m n a d : Nat}
    {W : Nat→Fin n→Fin d→R} {W0 : Fin n→Fin d→R}
    {Z : Nat→CentroidBlock m→Fin d→R} {o : Fin n→CentroidBlock m}
    {good : CentroidBlock m→Prop} {A : Fin (a+1)→CentroidBlock m} {s : Nat→R} {K H Q S G : R}
    {fr : PhysicalMixedFrameTail Z W o good s K H Q S G} {v : CentroidBlock m→Fin d→R}
    (pk : SimplexCompactCovering W W0 Z o good A s K S v id)
    (r : CenteredSimplexPhysicalRates W W0 Z o good A s K H Q S G fr v pk)
    (z : pk.weight=0) (ag : ∀ i,good (A i)) (ai : Function.Injective A) (K0 : 0≤K) :
    PhysicalFlatCenteredGroup W Z o good A s K H Q S G fr v where
  α := pk.α
  ap := pk.ap
  am := pk.am
  w := r.w
  wp := r.wp
  wz := z ▸ r.wl
  head := pk.val
  own := fun t=>orthogonalResidual (fun i=>W t (pk.p i)) (pk.h t)
    (coordinates (fun i=>Z t (A i)) (pk.α t))
  ownL := r.ownMacroL
  macroL := r.macroL
  within := covered_raw_within_rate (fun t i=>Z t (A i)) pk.α s pk.major K K0 pk.ap
    pk.major0 pk.majorN (fun t i j ne=>fr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 _ _ _ (ag i) (ag j)
      (fun h=>ne (ai h))) pk.majorL
  room := r.scaleRoom
  rawL := r.rawScaledL
  rawBound i := by
    obtain ⟨N,H⟩ := r.fine i 1 (by grind only)
    refine ⟨1,by grind only,N,?_⟩
    intro t ht
    have H' := H t ht
    unfold realAbs
    split <;> grind only

noncomputable def PhysicalFlatCenteredGroup.ofSingleton {m n d : Nat}
    {W : Nat→Fin n→Fin d→R} {Z : Nat→CentroidBlock m→Fin d→R} {o : Fin n→CentroidBlock m}
    {good : CentroidBlock m→Prop} {s : Nat→R} {K H Q S G : R}
    {fr : PhysicalMixedFrameTail Z W o good s K H Q S G} {v : CentroidBlock m→Fin d→R}
    (D : CentroidBlock m) (dg : good D)
    (wz : RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0) 0)
    (ownL : ∀ j,RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0*Z t D j) (v D j))
    (proj : ∀ j,RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0*
      orthogonalResidual (W t) (fr.2.2.2.2.2.2.2.1 t) (Z t D) j) (v D j)) :
    PhysicalFlatCenteredGroup W Z o good (a:=0) (fun _=>D) s K H Q S G fr v where
  α := fun _ _=>1
  ap := fun _ _=>by grind only
  am := fun _=>by rw [AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero]
  w := fun t=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0
  wp := fun _=>compact_weight_positive _ _
  wz := wz
  head := v D
  own := fun t=>Z t D
  ownL := ownL
  macroL j := by
    simpa only [coordinates,AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size,
      AwgnFieldToolkit.add_zero,Lean.Grind.Semiring.one_mul] using proj j
  within i j := by
    have eq : i=j := Fin.ext (by have a:=i.isLt;have b:=j.isLt;omega)
    subst j
    have E t : s t*s t*zeroSelfDeficit (fun _ : Fin 1=>Z t D) K i i*1/1=0 := by
      simp only [zeroSelfDeficit,ite_true,AwgnFieldToolkit.mul_zero,AwgnFieldToolkit.zero_mul]
      have h := AwgnFieldToolkit.div_mul_cancel (a:=(0:R)) (show (1:R)≠0 by grind only)
      grind only
    simpa only [E] using limit_const (0:R)
  room i := by
    have E t : s t/(compactSiteWeight (fun _ : Fin 1=>Z t D) 0*1)=s t*centroidRawProfile (Z t D) := by
      let w := compactSiteWeight (fun _ : Fin 1=>Z t D) 0
      have p : 0<w := compact_weight_positive _ _
      have z : w≠0 := by grind only
      have M : w*centroidRawProfile (Z t D)=1 := compact_weight_profile_mass _ _
      rw [Lean.Grind.Semiring.mul_one]
      change s t/w=s t*centroidRawProfile (Z t D)
      have h := AwgnFieldToolkit.div_mul_cancel (a:=s t) z
      have h' := AwgnFieldToolkit.div_mul_cancel (a:=(1:R)) z
      grind only
    simpa only [E] using fr.1 D dg
  rawL _ := proj
  rawBound i := by
    refine ⟨1,by grind only,0,?_⟩
    intro t _
    let w := compactSiteWeight (fun _ : Fin 1=>Z t D) 0
    change realAbs (w/(w*1))≤1
    have p : 0<w := compact_weight_positive _ _
    have z : w≠0 := by grind only
    have H := AwgnFieldToolkit.div_mul_cancel (a:=w) z
    have H' := AwgnFieldToolkit.div_mul_cancel (a:=(1:R)) z
    have E : w/(w*1)=1 := by grind only
    rw [E]
    unfold realAbs
    split <;> grind only

end AwgnCompletion
open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for ax in ← Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains ax do
          throwError m!"unexpected axiom {ax} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
