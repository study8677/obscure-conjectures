import AWGNOwnRowsCompactProfiles
import AWGNExactHyperplaneCompression

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot finSum finSum_zero)

def InCommonNormalPlane {n : Nat} (e x : Fin (n+3)→R) : Prop :=
  (∀ i : Fin n,x (Fin.castAdd 3 i)=0) ∧ dot e x=0

/-- Compress the intersection of the fixed owner-normal space and a
nonzero heavy-axis hyperplane to a real plane, with exact dot products. -/
theorem compress_fixed_common_normal_plane {n : Nat}
    (e : Fin (n+3)→R) (eh : ∀ i : Fin n,e (Fin.castAdd 3 i)=0)
    (ep : 0<dot e e) :
    ∃ Q : (Fin (n+3)→R)→Fin 2→R,
      ∀ x y,InCommonNormalPlane e x→InCommonNormalPlane e y→dot (Q x) (Q y)=dot x y := by
  let tail := fun (q : Fin (n+3)→R) (i : Fin 3)=>q (Fin.natAdd n i)
  have tailDot x y (hx : ∀ i : Fin n,x (Fin.castAdd 3 i)=0) : dot (tail x) (tail y)=dot x y := by
    unfold dot
    rw [AwgnFieldProjection.finSum_partition (m:=n) (k:=3)]
    have H : (fun j : Fin n=>x (Fin.castAdd 3 j)*y (Fin.castAdd 3 j))=fun _=>0 := by
      funext j
      rw [hx j,AwgnFieldToolkit.zero_mul]
    rw [H,finSum_zero,AwgnFieldToolkit.zero_add]
  obtain ⟨Q,hQ⟩ := exact_hyperplane_compression (tail e) (by rw [tailDot e e eh];exact ep)
  refine ⟨fun x=>Q (tail x),fun x y hx hy=>?_⟩
  rw [hQ _ _ (by rw [tailDot e x eh];exact hx.2) (by rw [tailDot e y eh];exact hy.2),tailDot x y hx.1]

theorem scaled_normal_plane {n : Nat} (e x : Fin (n+3)→R) (a : R)
    (h : InCommonNormalPlane e x) : InCommonNormalPlane e (fun j=>a*x j) := by
  refine ⟨fun i=>by change a*x (Fin.castAdd 3 i)=0;rw [h.1 i,AwgnFieldToolkit.mul_zero],?_⟩
  rw [dot_scale_right_real,h.2,AwgnFieldToolkit.mul_zero]

theorem common_plane_bounded_macro_selector {n k : Nat}
    (e p : Fin (n+3)→R) (z : Fin (k+1)→Fin (n+3)→R)
    (eh : ∀ i : Fin n,e (Fin.castAdd 3 i)=0) (ep : 0<dot e e)
    (ph : InCommonNormalPlane e p) (pp : 0<dot p p)
    (zh : ∀ i,InCommonNormalPlane e (z i)) (pol : ∀ i,dot p (z i)≤0) :
    ∃ E : List (Fin (k+1)×Fin (k+1)),k*(k-1)≤2*E.length ∧ NoMixedOrientation E ∧
      (∀ e∈E,e.1≠e.2) ∧ 0≤realListSum E (fun e=>dot (z e.1) (z e.2)) := by
  obtain ⟨Q,H⟩ := compress_fixed_common_normal_plane e eh ep
  obtain ⟨E,L,D,N,S⟩ := mixed_planar_bounded_macro_selector (fun i=>Q (z i)) (Q p)
    (by rw [H p p ph ph];exact pp) (fun i=>by rw [H p (z i) ph (zh i)];exact pol i)
  have T : (fun f : Fin (k+1)×Fin (k+1)=>dot (Q (z f.1)) (Q (z f.2)))=
      (fun f=>dot (z f.1) (z f.2)) := funext (fun f=>H _ _ (zh _) (zh _))
  exact ⟨E,L,D,N,by rwa [T] at S⟩

theorem common_plane_independent_polar_products {n k : Nat}
    (e p q : Fin (n+3)→R) (z : Fin k→Fin (n+3)→R)
    (eh : ∀ i : Fin n,e (Fin.castAdd 3 i)=0) (ep : 0<dot e e)
    (ph : InCommonNormalPlane e p) (qh : InCommonNormalPlane e q) (pp : 0<dot p p)
    (zh : ∀ i,InCommonNormalPlane e (z i)) (polp : ∀ i,dot p (z i)≤0) (polq : ∀ i,dot q (z i)≤0)
    (cross : dot p q≤0) (det : 0<dot p p*dot q q-dot p q*dot p q) :
    ∀ i j,0≤dot (z i) (z j) := by
  obtain ⟨Q,H⟩ := compress_fixed_common_normal_plane e eh ep
  have Z := mixed_planar_two_polar_receivers_nonnegative (fun i=>Q (z i)) (Q p) (Q q)
    (by rwa [H p p ph ph]) (by rwa [H p q ph qh])
    (by rwa [H p p ph ph,H q q qh qh,H p q ph qh])
    (fun i=>by rw [H p (z i) ph (zh i)];exact polp i) (fun i=>by rw [H q (z i) qh (zh i)];exact polq i)
  intro i j
  have T := Z i j
  rwa [H _ _ (zh i) (zh j)] at T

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
