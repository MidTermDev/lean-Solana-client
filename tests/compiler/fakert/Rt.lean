-- A runtime with nothing in it: the driver must say which function it needs. Compiled as the input
-- itself (case default-include), its own directory is searched first, so it is loaded twice.
namespace Rt
def nothing : UInt64 := 0
end Rt
