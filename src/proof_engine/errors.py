class ProofEngineError(Exception):
    """Base class for expected, user-facing proof-engine failures."""


class ValidationError(ProofEngineError):
    """One or more fail-closed validation gates rejected the state."""


class ConflictError(ProofEngineError):
    """A managed-file or concurrent-write conflict was detected."""


class LockError(ProofEngineError):
    """The project registry lock could not be acquired safely."""
