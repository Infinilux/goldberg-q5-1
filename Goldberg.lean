import Goldberg.QuotientCommonTheta
import Goldberg.RestrictedWitness
import Goldberg.Reduction
import Goldberg.Clubs
import Goldberg.InternalClubs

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
