"""Fail-closed proof-engineering infrastructure."""

import sys

from .version import __version__


def _configure_utf8_stdio() -> None:
    """Keep machine-readable output independent of the Windows code page."""

    for stream in (sys.stdout, sys.stderr):
        reconfigure = getattr(stream, "reconfigure", None)
        if callable(reconfigure):
            reconfigure(encoding="utf-8", errors="strict")
        encoding = getattr(stream, "encoding", None)
        if not encoding or "\u20ac".encode(encoding) != b"\xe2\x82\xac":
            raise RuntimeError("Proof Engine stdio must encode Unicode as strict UTF-8")


_configure_utf8_stdio()

__all__ = ["__version__"]
