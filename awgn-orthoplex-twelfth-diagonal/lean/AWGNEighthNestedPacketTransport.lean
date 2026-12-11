import AWGNEighthPhysicalTwoPairsExteriorDispatch
import AWGNCoveringPairPacketShift

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm CoordinateIndependent)
open AwgnBisection (StrictSteps)

theorem nested_normalized_pair_packet_along {n d : Nat}
    (W : Nat→Fin n→Fin d→R) (hw : ∀ t,CoordinateIndependent (W t))
    (Z : Nat→Fin 2→Fin d→R) (s : Nat→R) (α : Nat→Fin 2→R)
    (w : Nat→R) (a p : Fin d→R) (σ : Nat→Nat) (σs : StrictSteps σ)
    (H : normalizedPhysicalPairPacket W hw Z s α w a p) :
    normalizedPhysicalPairPacket (fun t=>W (σ t)) (fun t=>hw (σ t)) (fun t=>Z (σ t))
      (fun t=>s (σ t)) (fun t=>α (σ t)) (fun t=>w (σ t)) a p := by
  obtain ⟨ap,pL,sc,ar,δ,δp,δL,δB⟩ := H
  let L := fun (f : Nat→R) (c : R) (P : RealConverges f c)=>limit_along_strict_steps f c P σ σs
  refine ⟨fun t=>ap (σ t),fun j=>L _ _ (pL j),L _ _ sc,fun i=>L _ _ (ar i),
    fun t=>δ (σ t),fun t=>δp (σ t),fun j=>L _ _ (δL j),fun i=>?_⟩
  have ge t : t≤σ t := by
    induction t with
    | zero => exact Nat.zero_le _
    | succ t ih => have H := σs t; omega
  obtain ⟨N,B⟩ := δB i
  exact ⟨N,fun t ht=>B _ (Nat.le_trans ht (ge t))⟩

theorem nested_exterior_rates_along {m n : Nat}
    (W : Nat→Fin n→Fin (n+4)→R) (hw : ∀ t,CoordinateIndependent (W t)) (W0 : Fin n→Fin (n+4)→R)
    (Z : Nat→CentroidBlock m→Fin (n+4)→R) (s : Nat→R) (K : R)
    (A B : Fin 2→CentroidBlock m) (D : CentroidBlock m)
    (α β : Nat→Fin 2→R) (w u : Nat→R)
    (v : CentroidBlock m→Fin (n+4)→R) (p q : Fin (n+4)→R) (L M : R)
    (σ : Nat→Nat) (σs : StrictSteps σ)
    (H : EighthPhysicalExteriorRates W hw W0 Z s K A B D α β w u v p q L M)
    (LM : RealConverges (fun t=>w t*u t) 0) :
    EighthPhysicalExteriorRates (fun t=>W (σ t)) (fun t=>hw (σ t)) W0
      (fun t=>Z (σ t)) (fun t=>s (σ t)) K A B D (fun t=>α (σ t)) (fun t=>β (σ t))
      (fun t=>w (σ t)) (fun t=>u (σ t)) v p q L M := by
  let S := fun (f : Nat→R) (c : R) (P : RealConverges f c)=>limit_along_strict_steps f c P σ σs
  refine ⟨H.orthRows,H.orthOwned,H.ownedNonzero,H.orthLimits,?_,?_,?_,?_,?_,?_⟩
  · obtain ⟨N,N0,Nl,Ns⟩ := H.shrinkA
    exact ⟨fun t=>N (σ t),fun t=>N0 (σ t),fun t=>Nl (σ t),S _ _ Ns⟩
  · obtain ⟨N,N0,Nl,Ns⟩ := H.shrinkB
    exact ⟨fun t=>N (σ t),fun t=>N0 (σ t),fun t=>Nl (σ t),S _ _ Ns⟩
  · dsimp only
    intro h
    obtain ⟨a,b,c⟩ := H.fullA h
    exact ⟨fun j=>S _ _ (a j),fun i j=>S _ _ (b i j),fun i=>S _ _ (c i)⟩
  · dsimp only
    intro h
    obtain ⟨a,b,c⟩ := H.fullB h
    exact ⟨fun j=>S _ _ (a j),fun i j=>S _ _ (b i j),fun i=>S _ _ (c i)⟩
  · exact fun j=>S _ _ (H.fullD j)
  · exact ⟨fun _=>S _ _ (H.cross.1 LM),S _ _ H.cross.2.1,S _ _ H.cross.2.2⟩

theorem nested_exterior_rates_swap {m n : Nat}
    (W : Nat→Fin n→Fin (n+4)→R) (hw : ∀ t,CoordinateIndependent (W t)) (W0 : Fin n→Fin (n+4)→R)
    (Z : Nat→CentroidBlock m→Fin (n+4)→R) (s : Nat→R) (K : R)
    (A B : Fin 2→CentroidBlock m) (D : CentroidBlock m)
    (α β : Nat→Fin 2→R) (w u : Nat→R)
    (v : CentroidBlock m→Fin (n+4)→R) (p q : Fin (n+4)→R) (L M : R)
    (H : EighthPhysicalExteriorRates W hw W0 Z s K A B D α β w u v p q L M) :
    EighthPhysicalExteriorRates W hw W0 Z s K B A D β α u w v q p M L := by
  refine ⟨H.orthRows,⟨H.orthOwned.2,H.orthOwned.1⟩,⟨H.ownedNonzero.2,H.ownedNonzero.1⟩,
    ?_,H.shrinkB,H.shrinkA,H.fullB,H.fullA,H.fullD,?_⟩
  · intro E e
    have V : E=p ∨ E=q ∨ E=v D := by
      rcases e with e|e|e
      · exact Or.inr (Or.inl e)
      · exact Or.inl e
      · exact Or.inr (Or.inr e)
    have h := H.orthLimits E V
    exact ⟨h.2,h.1⟩
  · dsimp only
    refine ⟨?_,H.cross.2.2,H.cross.2.1⟩
    intro h
    have Eq t : (u t*w t)=(w t*u t) := by grind only
    have S := H.cross.1 (by simpa only [Eq] using h)
    simpa only [Eq,dot_comm] using S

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
