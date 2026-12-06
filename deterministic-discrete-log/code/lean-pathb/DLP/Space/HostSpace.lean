import DLP.Engine
import DLP.Space.HostTrace

namespace DLP.Space

/-- The word-output TM2 host satisfies the exact time and space contract of the DLP engine. -/
theorem spaceHost : DLP.Engine.SpaceHost := hostCertificate

end DLP.Space
