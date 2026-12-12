import AWGNGeneralTwoAddLeft

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot basisVec)

theorem general_physical_two_rays_from_rescaled_limits {k : Nat} (hk₁ : 1≤k)
    (x y : Nat→Fin (2+k)→Fin ((2+k)+2)→R) (T : Nat→R) (K B : R)
    (w : Nat→Fin (2+k)→R) (ω : Fin (2+k)→R)
    (hT : DivergesPositively T) (ht : ∀ t,0<T t) (hk : 0≤K)
    (hw : ∀ t i,0<w t i ∧ w t i≤B)
    (hwL : ∀ i,RealConverges (fun t=>w t i) (ω i))
    (hh : ∀ i : Fin 2,ω (generalOppositeAnchor i)=0)
    (hfin : ∀ t r,w t (generalOppositeResidual r)=1)
    (hu : ∀ t i,dot (x t i) (x t i)=1 ∧ dot (y t i) (y t i)=1)
    (cap : ∀ t i j,i≠j→
      (T t*T t)*dot (x t i) (x t j)≤K ∧ (T t*T t)*dot (x t i) (y t j)≤K ∧
      (T t*T t)*dot (y t i) (x t j)≤K ∧ (T t*T t)*dot (y t i) (y t j)≤K)
    (v : Fin (2+k)→Fin ((2+k)+2)→R)
    (hraw : ∀ i k,RealConverges (fun t=>pairCenter (x t i) (y t i) k) 0)
    (hv : ∀ i k,RealConverges (fun t=>w t i*scaledCenter (x t) (y t) (T t) i k) (v i k))
    (ha : ∀ j k,RealConverges (fun t=>physicalAxis (x t) (y t) j k) (basisVec (Fin.castAdd 2 j) k))
    (hnz : ∀ i : Fin 2,∃ j,v (generalOppositeAnchor i) j≠0)
    (φ : R→R) (hφ0 : ∀ a,0≤φ a) (hφ1 : ∀ a,1+a≤φ a) :
    ∀ ε:R,0<ε→∃ N,∀ t,N≤t→
      4*((k:R)*(k:R)-(k:R))-ε≤orderedTangentEnergy φ (T t*T t) (pairedSites (x t) (y t)) := by
  by_cases E : PlanarAux.perp (arbitraryOppositePoint (v (generalOppositeAnchor 0)))
      (arbitraryOppositePoint (v (generalOppositeAnchor 1)))=0
  · exact general_physical_collinear_two_rays_from_rescaled_limits hk₁ x y T K B w ω hT ht hk hw hwL hh hfin hu cap
      v hraw hv ha hnz E φ hφ0 hφ1
  · exact general_physical_two_independent_add_left x y T K B w ω hT ht hk
      (fun t i=>⟨AwgnFieldToolkit.le_of_lt (hw t i).1,(hw t i).2⟩) hwL
      (hh 0) (hh 1) hfin hu cap v hraw hv ha E φ hφ0 hφ1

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
