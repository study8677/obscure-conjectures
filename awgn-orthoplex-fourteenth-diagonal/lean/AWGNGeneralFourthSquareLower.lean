import AWGNGeneralPairedOrigins
import AWGNSevenDimensionalSquareDispatch

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot)

theorem fourth_diagonal_square_lower {r : Nat} (hsize : 5≤r)
    (X : Nat→Fin (r+r)→Fin (r+2)→R) (T : Nat→R) (K : R)
    (hT : DivergesPositively T) (ht : ∀ t,0<T t) (hk : 0≤K)
    (hu : ∀ t i,dot (X t i) (X t i)=1)
    (cap : ∀ t i j,i≠j→(T t*T t)*dot (X t i) (X t j)≤K)
    (φ : R→R) (hφ0 : ∀ a,0≤φ a) (hφ1 : ∀ a,1+a≤φ a) :
    ∀ ε:R,0<ε→∃ N,∀ t,N≤t→4*(((r-2:Nat):R)*((r-2:Nat):R)-((r-2:Nat):R))-ε≤orderedTangentEnergy φ (T t*T t) (X t) := by
  apply eventual_lower_via_subsequence
  intro ζ hζ
  obtain ⟨σ,hσ,V,hV⟩ := AwgnSphere.unit_sphere_code_subsequence (fun t=>X (ζ t)) (fun t=>hu (ζ t))
  let rr := fun t=>ζ (σ t)
  let U := fun t=>X (rr t)
  let Tr := fun t=>T (rr t)
  let s := fun t=>Tr t*Tr t
  have hTr : DivergesPositively Tr :=
    divergence_along_strict_steps _ (divergence_along_strict_steps _ hT ζ hζ) σ hσ
  have sdiv : DivergesPositively s := positive_divergence_square Tr hTr
  have hss t : 0<s t := AwgnFieldToolkit.mul_pos (ht _) (ht _)
  have sdiv' : AwgnSphere.TendsPositiveInfinity s := by
    intro A
    obtain ⟨N,H⟩ := sdiv A
    exact ⟨N,fun t ht=>AwgnFieldToolkit.le_of_lt (H t ht)⟩
  have ⟨vunit,voff⟩ := AwgnSphere.converging_unit_code_limit U V s K hk
    (fun t=>hu (rr t)) hV sdiv' (fun i j ne=>⟨0,fun t _=>cap (rr t) i j ne⟩)
  have L := fourth_diagonal_reduce_to_paired_limit (m:=r+r) (d:=r+2) (k:=r-2) (by omega) (by omega) (by omega)
    V vunit voff U hV s K hk hss (fun t=>cap (rr t)) sdiv φ hφ0 hφ1
    (fun L O C hp hC hO hs pairs=> ?_)
  · exact ⟨σ,L⟩
  · have hs' : C.singularCount=r := by omega
    exact general_paired_origin_lower_square_scale hsize V L O C hp hO hs' pairs U hV vunit
      (fun t=>hu (rr t)) Tr K hTr (fun t=>ht (rr t)) hk (fun t=>cap (rr t)) φ hφ0 hφ1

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
