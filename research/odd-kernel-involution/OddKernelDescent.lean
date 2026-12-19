import Target
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.GroupTheory.Schreier
import Mathlib.Tactic.Group

namespace InvolutionCentralizer

private theorem sylow_two_eq_zpowers_of_central_involution
    {G : Type*} [Group G] (t : G) (central : t ∈ Subgroup.center G)
    (nontrivial : t ≠ 1) (square : t ^ 2 = 1)
    (P : Sylow 2 G) (cardP : Nat.card P = 2) :
    (P : Subgroup G) = Subgroup.zpowers t := by
  let Z := Subgroup.zpowers t
  have cardZ : Nat.card Z = 2 := by
    rw [Nat.card_zpowers]
    exact orderOf_eq_prime square nontrivial
  let : Finite Z := Nat.finite_of_card_ne_zero (by rw [cardZ]; decide)
  let : Finite P := Nat.finite_of_card_ne_zero (by rw [cardP]; decide)
  have : Z.Normal := ⟨fun n hn g => by
    have hcenter : n ∈ Subgroup.center G := (Subgroup.zpowers_le.mpr central) hn
    have commutes : g * n = n * g := Subgroup.mem_center_iff.mp hcenter g
    rw [commutes, mul_assoc, mul_inv_cancel, mul_one]
    exact hn⟩
  have pgroup : IsPGroup 2 Z :=
    isPGroup_iff_card_dvd_pow.mpr ⟨1, by rw [cardZ, pow_one]⟩
  have le : Z ≤ (P : Subgroup G) := pgroup.le_sylow_of_normal P
  exact (Subgroup.eq_of_le_of_card_ge le (by rw [cardZ, cardP])).symm

private theorem finite_of_fg_of_locally_finite_kernel
    {G Q : Type*} [Group G] [Group Q] [Group.FG G]
    (f : G →* Q) [Finite f.range] (hker : locallyFiniteGroup f.ker) :
    Finite G := by
  have : Finite (G ⧸ f.ker) := Finite.of_injective
    (QuotientGroup.quotientKerEquivRange f) (QuotientGroup.quotientKerEquivRange f).injective
  have : f.ker.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  obtain ⟨S, hS, finiteS⟩ := Group.fg_iff.mp (inferInstance : Group.FG f.ker)
  have finiteTop := hker S finiteS
  rw [hS] at finiteTop
  have finiteKer : Finite f.ker := Finite.of_injective
    (Subgroup.topEquiv (G := f.ker)).symm (Subgroup.topEquiv (G := f.ker)).symm.injective
  exact f.finite_iff_finite_ker_range.mpr ⟨finiteKer, inferInstance⟩

private theorem locallyFinite_of_embedding
    {G Q : Type*} [Group G] [Group Q] (f : G →* Q) (inj : Function.Injective f)
    (hQ : locallyFiniteGroup Q) : locallyFiniteGroup G := by
  intro S finiteS
  have finiteImage := hQ (f '' S) (finiteS.image f)
  rw [← MonoidHom.map_closure] at finiteImage
  let inclusion (x : Subgroup.closure S) : (Subgroup.closure S).map f :=
    ⟨f x.val, ⟨x.val, x.property, rfl⟩⟩
  exact Finite.of_injective inclusion (fun x y h =>
    Subtype.ext (inj (congrArg (fun z : (Subgroup.closure S).map f => z.val) h)))

private theorem locally_finite_of_kernel_and_target
    {G Q : Type*} [Group G] [Group Q]
    (f : G →* Q) (hker : locallyFiniteGroup f.ker) (hQ : locallyFiniteGroup Q) :
    locallyFiniteGroup G := by
  intro S finiteS
  let J := Subgroup.closure S
  let g := f.comp J.subtype
  have : Group.FG J := (Group.fg_iff_subgroup_fg J).mpr
    ((Subgroup.fg_iff J).mpr ⟨S, rfl, finiteS⟩)
  have image : g.range = J.map f := by
    rw [MonoidHom.range_comp, Subgroup.range_subtype]
  have : Finite g.range := by
    rw [image, show J = Subgroup.closure S from rfl, MonoidHom.map_closure]
    exact hQ (f '' S) (finiteS.image f)
  let inclusion : g.ker →* f.ker :=
    { toFun := fun x => ⟨x.val.val, x.property⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have inj : Function.Injective inclusion := by
    intro x y eq
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun z : f.ker => z.val) eq
  exact finite_of_fg_of_locally_finite_kernel g
    (locallyFinite_of_embedding inclusion inj hker)

/- The conjugation calculation and finite-kernel lifting proof are adapted from
ElonSG's CC BY 4.0 contribution to Kourovka 15.101. See README.md. -/

private theorem odd_word_conjugates {G : Type*} [Group G] (t u : G) (k : ℕ)
    (ht : t ^ 2 = 1) (hu : u ^ 2 = 1) (hp : (t * u) ^ (2 * k + 1) = 1) :
    (t * u) ^ k * t * ((t * u) ^ k)⁻¹ = u := by
  let d := t * u
  have ti : t⁻¹ = t := (mul_eq_one_iff_eq_inv.mp (by simpa [pow_two] using ht)).symm
  have ui : u⁻¹ = u := (mul_eq_one_iff_eq_inv.mp (by simpa [pow_two] using hu)).symm
  have inverted : MulAut.conj t d = d⁻¹ := by
    simp only [MulAut.conj_apply, d, mul_inv_rev, ti, ui, ← mul_assoc, ← pow_two, ht, one_mul]
  have exchange : t * (d ^ k)⁻¹ = d ^ k * t := by
    have same := (MulAut.conj t).map_inv (d ^ k)
    rw [map_pow, inverted, inv_pow, inv_inv] at same
    change t * (d ^ k)⁻¹ * t⁻¹ = d ^ k at same
    exact (mul_inv_eq_iff_eq_mul.mp same)
  have dpow : d ^ (2 * k) = d⁻¹ := by
    apply mul_eq_one_iff_eq_inv.mp
    rw [← pow_succ]
    exact hp
  change d ^ k * t * (d ^ k)⁻¹ = u
  calc
    _ = d ^ k * (d ^ k * t) := by rw [mul_assoc, exchange]
    _ = d ^ (2 * k) * t := by rw [← mul_assoc, ← pow_add, two_mul]
    _ = _ := by simp only [dpow, d, mul_inv_rev, ti, ui, mul_assoc, ← pow_two, ht, mul_one]

/-- An involution centralizer maps onto the centralizer in every quotient by a kernel whose elements have odd order. -/
theorem centralizer_involution_map_of_odd_order_kernel {G : Type*} [Group G] (t : G)
    (ht : t ^ 2 = 1) (N : Subgroup G) [N.Normal] (odd : ∀ x : N, Odd (orderOf x)) :
    let q := QuotientGroup.mk' N
    (Subgroup.centralizer ({t} : Set G)).map q =
      Subgroup.centralizer ({q t} : Set (G ⧸ N)) := by
  let q := QuotientGroup.mk' N
  let C := Subgroup.centralizer ({t} : Set G)
  change C.map q = Subgroup.centralizer ({q t} : Set (G ⧸ N))
  apply le_antisymm
  · intro z hz
    obtain ⟨x, hx, rfl⟩ := Subgroup.mem_map.mp hz
    apply Subgroup.mem_centralizer_singleton_iff.mpr
    simpa only [map_mul] using congrArg q (Subgroup.mem_centralizer_singleton_iff.mp hx)
  · intro z hz
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N z
    have comm := Subgroup.mem_centralizer_singleton_iff.mp hz
    change q g * q t = q t * q g at comm
    let u := g * t * g⁻¹
    have hu : u ^ 2 = 1 := by
      change (MulAut.conj g t) ^ 2 = 1
      rw [← map_pow, ht, map_one]
    have image : q u = q t := by
      change q (g * t * g⁻¹) = q t
      rw [map_mul, map_mul, map_inv, comm]
      group
    have dmem : t * u ∈ N := by
      apply (QuotientGroup.eq_one_iff _).mp
      change q (t * u) = 1
      rw [map_mul, image, ← pow_two, ← map_pow, ht, map_one]
    let d : N := ⟨t * u, dmem⟩
    obtain ⟨k, hk⟩ := odd d
    have hp : (t * u) ^ (2 * k + 1) = 1 := by
      rw [← hk]
      exact congrArg Subtype.val (pow_orderOf_eq_one d)
    let w := (t * u) ^ k
    have wN : w ∈ N := N.pow_mem dmem _
    have conjugate : w * t * w⁻¹ = u := odd_word_conjugates t u k ht hu hp
    have central : w⁻¹ * g ∈ C := by
      apply Subgroup.mem_centralizer_singleton_iff.mpr
      calc
        _ = w⁻¹ * u * g := by dsimp [u]; group
        _ = w⁻¹ * (w * t * w⁻¹) * g := by rw [conjugate]
        _ = _ := by group
    have qw : q w = 1 := (QuotientGroup.eq_one_iff w).mpr wN
    exact ⟨w⁻¹ * g, central, by rw [map_mul, map_inv, qw, inv_one, one_mul]⟩

theorem image_of_normal_sylow_two_of_odd_order_kernel
    {G Q : Type*} [Group G] [Group Q] (f : G →* Q)
    (surjective : Function.Surjective f) (odd : ∀ x : f.ker, Odd (orderOf x))
    (P : Sylow 2 G) [(P : Subgroup G).Normal] :
    ∃ R : Sylow 2 Q, (R : Subgroup Q) = (P : Subgroup G).map f := by
  let P' := (P : Subgroup G).map f
  have pGroup : IsPGroup 2 P' := P.isPGroup'.map f
  obtain ⟨R, leR⟩ := pGroup.exists_le_sylow
  refine ⟨R, le_antisymm ?_ leR⟩
  intro y hy
  obtain ⟨x, rfl⟩ := surjective y
  obtain ⟨k, hk⟩ := R.isPGroup' ⟨f x, hy⟩
  have hker : x ^ 2 ^ k ∈ f.ker := by
    change f (x ^ 2 ^ k) = 1
    rw [map_pow]
    exact congrArg Subtype.val hk
  let z : f.ker := ⟨x ^ 2 ^ k, hker⟩
  let m := orderOf z
  have vanish : (x ^ m) ^ 2 ^ k = 1 := by
    rw [← pow_mul, mul_comm, pow_mul]
    exact congrArg Subtype.val (pow_orderOf_eq_one z)
  let A := Subgroup.zpowers (x ^ m)
  have aGroup : IsPGroup 2 A := IsPGroup.of_card_dvd_pow (by
    simpa [A, Nat.card_zpowers] using orderOf_dvd_of_pow_eq_one vanish)
  have aLe : A ≤ (P : Subgroup G) :=
    sup_eq_left.mp (P.is_maximal' (P.isPGroup'.to_sup_of_normal_left aGroup) le_sup_left)
  have powered : (f x) ^ m ∈ P' := by
    rw [← map_pow]
    exact Subgroup.mem_map_of_mem f (aLe (Subgroup.mem_zpowers _))
  have coprime : Nat.Coprime 2 m := Nat.coprime_two_left.mpr (odd z)
  obtain ⟨b, hb⟩ := (pGroup.powEquiv coprime).surjective ⟨(f x) ^ m, powered⟩
  have eqInR : (⟨b.val, leR b.property⟩ : R) ^ m = (⟨f x, hy⟩ : R) ^ m :=
    Subtype.ext (congrArg (fun a : P' => (a : Q)) hb)
  have eq := (R.isPGroup'.powEquiv coprime).injective eqInR
  have hbVal : (b : Q) = f x := congrArg (fun a : R => (a : Q)) eq
  exact hbVal ▸ b.property

private theorem locallyFinite_of_surjective
    {G Q : Type*} [Group G] [Group Q] (f : G →* Q)
    (surjective : Function.Surjective f) (localG : locallyFiniteGroup G) :
    locallyFiniteGroup Q := by
  intro S finiteS
  classical
  choose lift hlift using surjective
  let T := Set.range (fun x : S => lift x.val)
  have : Finite S := finiteS
  have finiteT : T.Finite := Set.finite_range _
  have imageT : f '' T = S := by
    ext q
    constructor
    · rintro ⟨g, ⟨s, rfl⟩, rfl⟩
      simpa only [hlift] using s.property
    · intro h
      exact ⟨lift q, ⟨⟨q, h⟩, rfl⟩, hlift q⟩
  have := localG T finiteT
  rw [← imageT, ← MonoidHom.map_closure]
  exact Finite.of_surjective
    (fun g : Subgroup.closure T =>
      (⟨f g.val, Subgroup.mem_map_of_mem f g.property⟩ : (Subgroup.closure T).map f))
    (by
      rintro ⟨_, g, hg, rfl⟩
      exact ⟨⟨g, hg⟩, rfl⟩)

theorem marked_centralizer_descends_through_odd_order_kernel
    {G : Type*} [Group G] (t : G) (nonidentity : t ≠ 1) (square : t ^ 2 = 1)
    (N : Subgroup G) [N.Normal] (odd : ∀ x : N, Odd (orderOf x))
    (localC : locallyFiniteGroup (Subgroup.centralizer ({t} : Set G)))
    (P : Sylow 2 (Subgroup.centralizer ({t} : Set G))) (cardP : Nat.card P = 2) :
    let q := QuotientGroup.mk' N
    q t ≠ 1 ∧ q t ^ 2 = 1 ∧
    locallyFiniteGroup (Subgroup.centralizer ({q t} : Set (G ⧸ N))) ∧
    ∃ R : Sylow 2 (Subgroup.centralizer ({q t} : Set (G ⧸ N))), Nat.card R = 2 := by
  let q := QuotientGroup.mk' N
  let C := Subgroup.centralizer ({t} : Set G)
  let D := Subgroup.centralizer ({q t} : Set (G ⧸ N))
  change q t ≠ 1 ∧ q t ^ 2 = 1 ∧ locallyFiniteGroup D ∧ ∃ R : Sylow 2 D, Nat.card R = 2
  have survives : q t ≠ 1 := by
    intro h
    let tN : N := ⟨t, (QuotientGroup.eq_one_iff t).mp h⟩
    have card : orderOf tN = 2 :=
      orderOf_eq_prime (Subtype.ext square) (fun h => nonidentity (congrArg Subtype.val h))
    exact (by decide : ¬ Odd (2 : ℕ)) (card ▸ odd tN)
  have image : C.map q = D := centralizer_involution_map_of_odd_order_kernel t square N odd
  let f : C →* D := (q.comp C.subtype).codRestrict D (fun g =>
    image ▸ Subgroup.mem_map_of_mem q g.property)
  have surjective : Function.Surjective f := by
    intro z
    have hz : z.val ∈ C.map q := image.symm ▸ z.property
    obtain ⟨g, hg, h⟩ := Subgroup.mem_map.mp hz
    exact ⟨⟨g, hg⟩, Subtype.ext h⟩
  let a : C := ⟨t, Subgroup.mem_centralizer_singleton_iff.mpr rfl⟩
  have central : a ∈ Subgroup.center C := by
    apply Subgroup.mem_center_iff.mpr
    intro g
    exact Subtype.ext (Subgroup.mem_centralizer_singleton_iff.mp g.property)
  have gen : (P : Subgroup C) = Subgroup.zpowers a :=
    sylow_two_eq_zpowers_of_central_involution a central
      (fun h => nonidentity (congrArg Subtype.val h)) (Subtype.ext square) P cardP
  have normal : (P : Subgroup C).Normal :=
    Subgroup.normal_of_le_center (gen ▸ Subgroup.zpowers_le.mpr central)
  let kernelInclusion : f.ker →* N :=
    (C.subtype.comp f.ker.subtype).codRestrict N (fun x =>
      (QuotientGroup.eq_one_iff x.val.val).mp (congrArg Subtype.val x.property))
  have kernelInj : Function.Injective kernelInclusion := by
    intro x y h
    exact Subtype.ext (Subtype.ext (congrArg (fun n : N => (n : G)) h))
  obtain ⟨R, hR⟩ := image_of_normal_sylow_two_of_odd_order_kernel f surjective (fun x => by
    rw [← orderOf_injective kernelInclusion kernelInj x]
    exact odd (kernelInclusion x)) P
  refine ⟨survives, by simp only [← map_pow, square, map_one], locallyFinite_of_surjective f surjective localC,
    R, ?_⟩
  rw [hR, gen, MonoidHom.map_zpowers, Nat.card_zpowers]
  exact orderOf_eq_prime (Subtype.ext (by change q t ^ 2 = 1; rw [← map_pow, square, map_one]))
    (fun h => survives (congrArg Subtype.val h))

/-- A counterexample descends through a locally finite normal subgroup of odd-order elements. -/
theorem counterexample_descends_through_locally_finite_odd_kernel
    {G : Type*} [Group G]
    (periodic : ∀ g : G, ∃ n : ℕ, 0 < n ∧ g ^ n = 1)
    (t : G) (nonidentity : t ≠ 1) (square : t ^ 2 = 1)
    (localC : locallyFiniteGroup (Subgroup.centralizer ({t} : Set G)))
    (P : Sylow 2 (Subgroup.centralizer ({t} : Set G))) (cardP : Nat.card P = 2)
    (N : Subgroup G) [N.Normal] (localN : locallyFiniteGroup N)
    (odd : ∀ x : N, Odd (orderOf x)) (notLocal : ¬ locallyFiniteGroup G) :
    (∀ g : G ⧸ N, ∃ n : ℕ, 0 < n ∧ g ^ n = 1) ∧
      (∃ s : G ⧸ N, s ≠ 1 ∧ s ^ 2 = 1 ∧
        locallyFiniteGroup (Subgroup.centralizer ({s} : Set (G ⧸ N))) ∧
        ∃ R : Sylow 2 (Subgroup.centralizer ({s} : Set (G ⧸ N))), Nat.card R = 2) ∧
      ¬ locallyFiniteGroup (G ⧸ N) := by
  let q := QuotientGroup.mk' N
  refine ⟨?_, ⟨q t, marked_centralizer_descends_through_odd_order_kernel
    t nonidentity square N odd localC P cardP⟩, ?_⟩
  · intro g
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective N g
    obtain ⟨n, pos, pow⟩ := periodic x
    exact ⟨n, pos, by rw [← map_pow, pow, map_one]⟩
  · intro localQ
    let toKernel : q.ker →* N := q.ker.subtype.codRestrict N (fun x =>
      (QuotientGroup.eq_one_iff x.val).mp x.property)
    have injective : Function.Injective toKernel := fun _ _ eq =>
      Subtype.ext (congrArg (fun n : N => (n : G)) eq)
    exact notLocal (locally_finite_of_kernel_and_target q
      (locallyFinite_of_embedding toKernel injective localN) localQ)


private theorem marked_centralizer_restricts_to_subgroup
    {G : Type*} [Group G] {t : G} (nonidentity : t ≠ 1) (square : t ^ 2 = 1)
    (localC : locallyFiniteGroup (Subgroup.centralizer ({t} : Set G)))
    (P : Sylow 2 (Subgroup.centralizer ({t} : Set G))) (cardP : Nat.card P = 2)
    (H : Subgroup G) (ht : t ∈ H) :
    let a : H := ⟨t, ht⟩
    a ≠ 1 ∧ a ^ 2 = 1 ∧ locallyFiniteGroup (Subgroup.centralizer ({a} : Set H)) ∧
      ∃ R : Sylow 2 (Subgroup.centralizer ({a} : Set H)), Nat.card R = 2 := by
  let a : H := ⟨t, ht⟩
  let C := Subgroup.centralizer ({t} : Set G)
  let D := Subgroup.centralizer ({a} : Set H)
  let f : D →* C := (H.subtype.comp D.subtype).codRestrict C (fun z =>
    Subgroup.mem_centralizer_singleton_iff.mpr
      (congrArg (fun y : H => (y : G)) (Subgroup.mem_centralizer_singleton_iff.mp z.property)))
  have injective : Function.Injective f := fun _ _ h =>
    Subtype.ext (Subtype.ext (congrArg (fun y : C => (y : G)) h))
  have aNontrivial : a ≠ 1 := fun h => nonidentity (congrArg Subtype.val h)
  have aSquare : a ^ 2 = 1 := Subtype.ext square
  let aD : D := ⟨a, Subgroup.mem_centralizer_singleton_iff.mpr rfl⟩
  let tC : C := ⟨t, Subgroup.mem_centralizer_singleton_iff.mpr rfl⟩
  have tCentral : tC ∈ Subgroup.center C := by
    apply Subgroup.mem_center_iff.mpr
    intro g
    exact Subtype.ext (Subgroup.mem_centralizer_singleton_iff.mp g.property)
  have gen : (P : Subgroup C) = Subgroup.zpowers tC :=
    sylow_two_eq_zpowers_of_central_involution tC tCentral
      (fun h => nonidentity (congrArg Subtype.val h)) (Subtype.ext square) P cardP
  let : (P : Subgroup C).Normal :=
    Subgroup.normal_of_le_center (gen ▸ Subgroup.zpowers_le.mpr tCentral)
  let R : Sylow 2 D := Classical.choice (Sylow.nonempty : Nonempty (Sylow 2 D))
  obtain ⟨Q, comap⟩ := R.exists_comap_eq_of_injective (f := f) injective
  have same : (P : Subgroup C) = (Q : Subgroup C) :=
    (P.3 Q.isPGroup' (P.isPGroup'.le_sylow_of_normal Q)).symm
  have image : (Subgroup.zpowers aD).map f = (P : Subgroup C) := by
    rw [MonoidHom.map_zpowers, gen]
    rfl
  have pulled : (R : Subgroup D) = Subgroup.zpowers aD := by
    rw [← comap, ← same, ← image, Subgroup.comap_map_eq_self_of_injective injective]
  refine ⟨aNontrivial, aSquare, locallyFinite_of_embedding f injective localC, R, ?_⟩
  rw [pulled, Nat.card_zpowers]
  exact orderOf_eq_prime (Subtype.ext aSquare) (fun h => aNontrivial (congrArg Subtype.val h))

universe u

/-- The frozen problem is equivalent to its restriction to finitely generated groups. -/
theorem wishpool_target_iff_finitely_generated : wishpool_target_prop.{u} ↔
    ∀ (G : Type u) [Group G] [Group.FG G],
      (∀ g : G, ∃ n : ℕ, 0 < n ∧ g ^ n = 1) →
      (∃ t : G, t ≠ 1 ∧ t ^ 2 = 1 ∧
        locallyFiniteGroup (Subgroup.centralizer ({t} : Set G)) ∧
        ∃ P : Sylow 2 (Subgroup.centralizer ({t} : Set G)), Nat.card P = 2) →
      locallyFiniteGroup G := by
  constructor
  · intro all G _ _ periodic marked
    exact all G periodic marked
  · intro finitelyGenerated G _ periodic marked S finiteS
    obtain ⟨t, nonidentity, square, localC, P, cardP⟩ := marked
    let H := Subgroup.closure (insert t S)
    have ht : t ∈ H := Subgroup.subset_closure (Set.mem_insert _ _)
    let : Group.FG H := (Group.fg_iff_subgroup_fg H).mpr
      ((Subgroup.fg_iff H).mpr ⟨insert t S, rfl, finiteS.insert t⟩)
    have periodicH (g : H) : ∃ n : ℕ, 0 < n ∧ g ^ n = 1 := by
      obtain ⟨n, pos, power⟩ := periodic g.val
      exact ⟨n, pos, Subtype.ext power⟩
    have localH := finitelyGenerated H periodicH
      ⟨⟨t, ht⟩, marked_centralizer_restricts_to_subgroup nonidentity square localC P cardP H ht⟩
    obtain ⟨T, top, finiteT⟩ := Group.fg_iff.mp (inferInstance : Group.FG H)
    have finiteTop := localH T finiteT
    rw [top] at finiteTop
    let : Finite (⊤ : Subgroup H) := finiteTop
    let : Finite H := Finite.of_injective
      (Subgroup.topEquiv (G := H)).symm (Subgroup.topEquiv (G := H)).symm.injective
    have incl : Subgroup.closure S ≤ H := Subgroup.closure_mono (Set.subset_insert t S)
    exact Finite.of_injective (Subgroup.inclusion incl) (Subgroup.inclusion_injective incl)

end InvolutionCentralizer

#print axioms InvolutionCentralizer.centralizer_involution_map_of_odd_order_kernel
#print axioms InvolutionCentralizer.image_of_normal_sylow_two_of_odd_order_kernel
#print axioms InvolutionCentralizer.marked_centralizer_descends_through_odd_order_kernel
#print axioms InvolutionCentralizer.counterexample_descends_through_locally_finite_odd_kernel

#print axioms InvolutionCentralizer.wishpool_target_iff_finitely_generated
