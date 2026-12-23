/-
  VerifyAxioms.lean
  ------------------------------------------------------------------------------
  Exhaustive `#print axioms` audit for every exported Crown Jewel theorem across
  all 4 pillars and all 5 Palomar challenge discharges.
  Strictly verified within Lean's three standard axioms:
    [propext, Classical.choice, Quot.sound]
  Zero `sorryAx`, zero `Lean.ofReduceBool`, zero `Lean.trustCompiler`, zero custom axioms.
-/

import M03Effective
import Solution

-- Pillar 1: Effective Quantitative r_4(F_5^n) & Gowers U^3(F_5^n) Inverse Theorem
#print axioms M03Effective.exists_isotropic_subspace_f5
#print axioms M03Effective.fourAPFree_large_U3
#print axioms M03Effective.u3_to_phase_graph_energy
#print axioms M03Effective.phase_graph_to_affine_map
#print axioms M03Effective.darboux_decomposition_f5
#print axioms M03Effective.symplectic_twirl_bound_f5
#print axioms M03Effective.u3_inverse_f5_unconditional
#print axioms M03Effective.quadratic_correlation_to_affine_increment
#print axioms M03Effective.r4_F5_effective_sublinear
#print axioms M03Effective.r4_F5_sublinear_explicit

-- Pillar 2: Quadric Decoupling, Orthogonality Codimension Barrier & Bilinear Schur Norm
#print axioms M03Effective.QuadPoly.quadric_3_implies_4_closure
#print axioms M03Effective.QuadPoly.rank2_shear_interpolation_int
#print axioms M03Effective.QuadPoly.quadric_grid_single_vector_factorization
#print axioms M03Effective.QuadPoly.orthogonality_codimension_barrier
#print axioms M03Effective.bilinear_schur_operator_norm_f5
#print axioms M03Effective.isotropic_linearization_ceiling

-- Pillar 3: Zero-Fourier Spectral Positivity, Leng-Milicevic U^{2,r} Bridge & B18 Catch
#print axioms M03Effective.diffConv_pow_sum_eq_sum_sq
#print axioms M03Effective.spectral_positivity_all_groups_all_j
#print axioms M03Effective.u2r_one_eq_U2Sum
#print axioms M03Effective.u2_le_u2r_dyadic
#print axioms M03Effective.b18_trap10_f5_degeneracy
#print axioms M03Effective.b18_f7_affine_inequivalent
#print axioms M03Effective.b18_f7_automorphism_orders

-- Pillar 4: (Z/4Z)^n Sharp Threshold, Quadratic Half-Density Cap, Exact n=1..3 & 128-pt n=4
#print axioms M03Effective.Z4Threshold.z4_proper4APFree_iff_fiber_disjoint
#print axioms M03Effective.Z4Threshold.r4_z4_universal_upper_bound
#print axioms M03Effective.Z4Threshold.half_density_missing_diff_hyperplane
#print axioms M03Effective.Z4Threshold.r4_z4_ceiling_sharp_breakdown_ge4
#print axioms M03Effective.Z4Threshold.r4_z4_half_density_fibers_quadratic_cap
#print axioms M03Effective.Z4Threshold.r4_z4_strict_subhalf_ge8
#print axioms M03Effective.Z4Threshold.r4_z4_1_exact
#print axioms M03Effective.Z4Threshold.r4_z4_2_exact
#print axioms M03Effective.Z4Threshold.r4_z4_3_exact
#print axioms M03Effective.Z4Threshold.r4_z4_4_ge_128
#print axioms M03Effective.Z4Threshold.z4_supermultiplicative
#print axioms M03Effective.Z4Threshold.r4_z4_4k_ge_128_pow

-- Palomar Challenge Discharges & Non-Vacuity / Adversarial Controls
#print axioms M03Challenge.challenge_r4_F5_effective_sublinear
#print axioms M03Challenge.challenge_bilinear_schur_operator_norm_f5
#print axioms M03Challenge.challenge_spectral_positivity_all_groups_all_j
#print axioms M03Challenge.challenge_b18_f5_degeneracy_and_f7_separation
#print axioms M03Challenge.challenge_z4_sharp_threshold_and_quadratic_cap
#print axioms M03Effective.nonvacuity_f5_4ap_free
#print axioms M03Effective.adversarial_z4_dim4_cannot_hit_136
