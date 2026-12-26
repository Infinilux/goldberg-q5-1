import Goldberg.Answer
import Goldberg.QuotientCommonTheta
import Goldberg.RestrictedWitness
import Goldberg.Reduction
import Goldberg.Clubs
import Goldberg.InternalClubs
import Goldberg.MahloNormalMeasure
import Goldberg.MahloEmbedding
import Goldberg.Q52AtomicReflection
import Goldberg.Q52RegularStructure
import Goldberg.Q52ClosureJump
import Goldberg.Q52Uniformization
import Goldberg.Q52MeasureExistence
import Goldberg.Q52Alternative
import Goldberg.Q52TraceFilter
import Goldberg.Q52ClubCompleteness
import Goldberg.Q52SampleMeasure
import Goldberg.Q52HighNormalMeasure
import Goldberg.Q52LocalLos
import Goldberg.Q52FixedStratum
import Goldberg.Q52Ketonen
import Goldberg.Q52MeasureSelection
import Goldberg.Q52SVC
import Goldberg.Q52WellorderedUltrafilters
import Goldberg.Q52ClubMaster
import Goldberg.Q52Homogeneous
import Goldberg.Q52KetonenFixed
import Goldberg.Q52KetonenReflection
import Goldberg.Q52KetonenWf
import Goldberg.Q52MahloOrderType
import Goldberg.Q52StratumColor
import Goldberg.Q52StratumParameters
import Goldberg.Q52ApplicationIterates
import Goldberg.Q52CanonicalStratumPush
import Goldberg.Q52EmbeddingAntichains
import Goldberg.Q52KetonenEmbeddingOrder
import Goldberg.Q52LeastOrdinalPair
import Goldberg.Q52ReducedPower
import Goldberg.Q52StratumCarrier
import Goldberg.Q52StratumEndpoint
import Goldberg.Q52WellorderedCollection
import Goldberg.MahloReduction
import Goldberg.Q52CompletenessSpectrum
import Goldberg.Q52EmbeddingAntichainBound
import Goldberg.Q52OmegaJonsson
import Goldberg.Q52SampleReducedPower
import Goldberg.Q52SparseNormalStratum
import Goldberg.Q52ThinAtomicity
import Goldberg.Q52TraceExtension
import Goldberg.Q52InvariantFilter
import Goldberg.Q52LiveAtomOrbit
import Goldberg.Q52NormalKetonenStrata
import Goldberg.Q52SparseClubCompleteness
import Goldberg.Q52SparseSampleCompleteness
import Goldberg.Q52SparseSuccessor

/- The internal ZF statement and the separate predicate-level theorem.
Inspect the hypotheses with #check as well as the reports in Audit.lean. -/
#check Goldberg.Internal.question_of_data
#check Goldberg.Internal.Frame.atomic
#check Goldberg.Height.atomic_from_images

#check Goldberg.Internal.question_of_frameData

-- Uniform Scott bound and common threshold for the actual quotient.
#check Goldberg.Internal.exactQuotient_exists
#check Goldberg.Internal.uniform_small_parameters
#check Goldberg.Internal.quotient_common_theta

-- Original existential Question 5.1, plus the actual regular-cardinal supply and eventual answer.
#check Goldberg.Internal.unbounded_regulars_of_rankBerkeley
#check Goldberg.Internal.eventual_of_rankBerkeley
#check Goldberg.Internal.question_5_1

-- Q5.2: conditional research progress only; not a proof of Question52.
#check Goldberg.Internal.Question52
#check Goldberg.Internal.wellfounded_measurable_normal_measure
#check Goldberg.Internal.weaklyMahlo_of_normal_ultra_uniformization

#check Goldberg.Internal.weaklyMahlo_of_regular_closure_jump

-- Q5.2 parallel research: sufficient conditions and genuine partial results.
#check Goldberg.Internal.question52_below_rankBerkeley
#check Goldberg.Internal.question52_counterexample_last_and_sup
#check Goldberg.Internal.first_closure_jump_above_of_rankBerkeley
#check Goldberg.Internal.question52_or_first_jump_of_moved_small_cofinality
#check Goldberg.Internal.question52_iff_stationary_limit
#check Goldberg.Internal.cofinality_stratum_reflects_iff
#check Goldberg.Internal.pool_uniform_large_coordinate
#check Goldberg.Internal.ordinal_filter_wellfounded_extension

-- Integrated unconditional high-measure theorem and remaining conditional Q5.2 routes.
#check Goldberg.Internal.unbounded_normal_measures_of_rankBerkeley
#check Goldberg.Internal.unbounded_wellfounded_measurables_of_rankBerkeley
#check Goldberg.Internal.ordinaryClub_etaComplete_of_asc
#check Goldberg.Internal.sampleFilter_etaComplete_of_asc
#check Goldberg.Internal.normal_ultra_sees_wellordered_pool_regular
#check Goldberg.Internal.trace_filter_normal_extension_mahlo
#check Goldberg.Internal.uniform_pool_fullness_obstruction
#check Goldberg.Internal.question52_or_unbounded_singular_limit_gaps

-- Additional independently checked Q5.2 reductions (the unrestricted question remains open).
#check Goldberg.Internal.wellordered_full_stationary_measures_of_rankBerkeley
#check Goldberg.Internal.weaklyMahlo_of_local_product_cover
#check Goldberg.Internal.trace_filter_weak_normal_extension_mahlo
#check Goldberg.Internal.no_regressive_stationary_with_locally_bounded_club_pool
#check Goldberg.Internal.actual_successor_compression_carrier_not_atomic
#check Goldberg.Internal.smap_fixed_stratum_on_ordinary_club
#check Goldberg.Internal.normal_ultra_sees_small_family_regular

-- Source formalization and fixed-stratum refinements.
#check Goldberg.Internal.ketonen_wellfounded
#check Goldberg.Internal.ketonen_rank_graph
#check Goldberg.Internal.ketonen_rank_layer_tailClosed
#check Goldberg.Internal.fixed_stratum_atomic_cover_of_rankBerkeley
#check Goldberg.Internal.normal_measures_atomic_or_weaklyMahlo_of_rankBerkeley
#check Goldberg.Internal.er_homogeneous_threshold_exists
#check Goldberg.Internal.rankBerkeley_weaklyMahlo_orderType
#check Goldberg.Internal.orbit_seed_selects_stratum_atom_of_homogeneous_color
#check Goldberg.Internal.master_closed_nonregular_image

-- Checked current literature and the unconditional stratum-seed results.
#check Goldberg.Internal.wellordered_collection_of_rankBerkeley
#check Goldberg.Internal.rankBerkeley_unbounded_weak_normal_atomic_stratum
#check Goldberg.Internal.rankBerkeley_unbounded_measured_weak_normal_atomic_stratum
#check Goldberg.Internal.canonical_stratum_ketonen_predecessor
#check Goldberg.Internal.rankBerkeley_unbounded_canonical_Ketonen_strata
#check Goldberg.Internal.sample_normal_seed_of_rankBerkeley
#check Goldberg.Internal.rp_ordinal_reduced_power_bound
#check Goldberg.Internal.rp_no_long_sparse_family_of_rankBerkeley
#check Goldberg.Internal.ketonen_power_pullback_of_rank
#check Goldberg.Internal.application_antichain_cardinal_bound
